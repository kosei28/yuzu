//! 4-phase module emission: hoisted functions/externs, topologically sorted `const`s,
//! two-pass inline `mod` namespace objects with exports, and file-root executable statements.

use yuzu_analysis::analyze_module_consts;
use yuzu_base::fx_index_map;
use yuzu_hir::Visibility;
use yuzu_ty::{EffectAbi, ScopeOwner, TirConst, TirFn, TirItem, TirMod};

use crate::ast::{JsExpr, JsPat, JsStmt};
use crate::hygiene::HygieneScope;
use crate::naming::{async_internal_export_name, is_dual_exported_fn};

use super::expr::EmitTarget;
use super::{FnLowerer, ModuleLowerer};

impl ModuleLowerer<'_> {
    pub(super) fn emit_fns_and_externs(
        &mut self,
        items: &[TirItem],
        out: &mut Vec<JsStmt>,
        is_root: bool,
    ) {
        for item in items {
            match item {
                TirItem::Mod(m) => self.emit_fns_and_externs(&m.items, out, false),
                TirItem::Fn(f) => self.emit_fn(f, out, is_root),
                TirItem::ExternBlock(eb) => self.emit_extern_block(eb, out, is_root),
                TirItem::Const(_) => {}
            }
        }
    }

    fn emit_fn(&mut self, f: &TirFn, out: &mut Vec<JsStmt>, is_root: bool) {
        let mut hygiene = self.new_hygiene();
        let mut params =
            Vec::with_capacity(f.params.len() + usize::from(f.abi == EffectAbi::WithCtx));
        let mut body = Vec::new();
        {
            let mut fn_lower = FnLowerer::new(self, &mut hygiene, f.is_async);
            if f.abi == EffectAbi::WithCtx {
                params.push("$ctx".to_owned());
                fn_lower.active_ctx.push("$ctx".to_owned());
            }
            for &(lid, sym, _) in &f.params {
                let raw = fn_lower.m.interner.resolve(sym);
                params.push(fn_lower.hygiene.bind_local(lid, raw));
            }
            fn_lower.lower_expr_into(&f.body, &EmitTarget::Return, &mut body);
        }
        let final_body = if f.is_async {
            self.wrap_async_task_body(body)
        } else {
            body
        };

        let raw_name = self.interner.resolve(f.name).to_owned();
        let name = self.def_name(f.def_id);
        if is_root && is_dual_exported_fn(f, self.tys) {
            self.exported_async_internals.insert(f.def_id);
            out.push(JsStmt::FnDecl {
                is_export: true,
                is_async: false,
                name: name.clone(),
                params: params.clone(),
                body: final_body,
            });
            self.emit_public_js_async_wrapper(f.def_id, raw_name, JsExpr::Ident(name), params, out);
        } else {
            let direct_export = is_root && f.visibility == Visibility::Public && raw_name == name;
            out.push(JsStmt::FnDecl {
                is_export: direct_export,
                is_async: false,
                name: name.clone(),
                params,
                body: final_body,
            });
            if is_root && f.visibility == Visibility::Public && raw_name != name {
                out.push(JsStmt::ExportAlias {
                    local: name,
                    exported: raw_name,
                });
            }
        }
    }

    pub(super) fn emit_consts_topologically(
        &mut self,
        items: &[TirItem],
        module_hygiene: &mut HygieneScope,
        out: &mut Vec<JsStmt>,
    ) {
        let order = analyze_module_consts(items);
        for (c, is_root) in order.ordered {
            self.emit_const(c, module_hygiene, out, is_root);
        }
    }

    pub(super) fn emit_top_level_stmts(
        &mut self,
        stmts: &[yuzu_ty::TirStmt],
        module_hygiene: &mut HygieneScope,
        out: &mut Vec<JsStmt>,
    ) {
        if stmts.is_empty() {
            return;
        }
        let mut fn_lower = FnLowerer::new(self, module_hygiene, false);
        for stmt in stmts {
            fn_lower.lower_stmt(stmt, out);
        }
    }

    fn emit_const(
        &mut self,
        c: &TirConst,
        const_hygiene: &mut HygieneScope,
        out: &mut Vec<JsStmt>,
        is_root: bool,
    ) {
        let mut init_stmts = Vec::new();
        let val = {
            let mut fn_lower = FnLowerer::new(self, const_hygiene, false);
            fn_lower.lower_expr_to_value(&c.value, &mut init_stmts)
        };
        const_hygiene.restore_locals(fx_index_map());

        out.extend(init_stmts);
        let raw_name = self.interner.resolve(c.name).to_owned();
        let name = self.def_name(c.def_id);
        let direct_export = is_root && c.visibility == Visibility::Public && raw_name == name;
        out.push(JsStmt::VarDecl {
            is_export: direct_export,
            is_const: true,
            pat: JsPat::Ident(name.clone()),
            init: Some(val),
        });
        if is_root && c.visibility == Visibility::Public && raw_name != name {
            out.push(JsStmt::ExportAlias {
                local: name,
                exported: raw_name,
            });
        }
    }

    /// Emit all inline `mod` namespace objects in two sub-phases so forward `pub use B;`,
    /// parent `pub use A;`, and mutually cyclic `pub use` between inline `mod`s never hit
    /// a JavaScript TDZ `ReferenceError`:
    /// 3a. Declare empty shell objects (`export const A = {};`) for every inline `mod`.
    /// 3b. Populate each module's properties via direct member assignment (`JsStmt::AssignProp`),
    ///     using `$yuzuDefine` for `"__proto__"` to avoid prototype mutation and `Object` shadowing.
    pub(super) fn emit_mod_objects(
        &mut self,
        items: &[TirItem],
        out: &mut Vec<JsStmt>,
        is_root: bool,
    ) {
        self.emit_mod_shells(items, out, is_root);
        self.emit_mod_bodies(items, out);
    }

    fn emit_mod_shells(&mut self, items: &[TirItem], out: &mut Vec<JsStmt>, is_root: bool) {
        for item in items {
            if let TirItem::Mod(m) = item {
                self.emit_mod_shells(&m.items, out, false);
                let raw_name = self.interner.resolve(m.name).to_owned();
                let mod_name = self.def_name(m.def_id);
                let direct_export =
                    is_root && m.visibility == Visibility::Public && raw_name == mod_name;
                out.push(JsStmt::VarDecl {
                    is_export: direct_export,
                    is_const: true,
                    pat: JsPat::Ident(mod_name.clone()),
                    init: Some(JsExpr::Object(Vec::new())),
                });
                if is_root && m.visibility == Visibility::Public && raw_name != mod_name {
                    out.push(JsStmt::ExportAlias {
                        local: mod_name,
                        exported: raw_name,
                    });
                }
            }
        }
    }

    fn emit_mod_bodies(&mut self, items: &[TirItem], out: &mut Vec<JsStmt>) {
        for item in items {
            if let TirItem::Mod(m) = item {
                self.emit_mod_bodies(&m.items, out);
                self.emit_single_mod_body(m, out);
            }
        }
    }

    fn emit_single_mod_body(&mut self, m: &TirMod, out: &mut Vec<JsStmt>) {
        let mod_name = self.def_name(m.def_id);
        let is_public_mod = self.public_mods.contains(&m.def_id);

        for sub in &m.items {
            match sub {
                TirItem::Fn(f) if f.visibility == Visibility::Public => {
                    let pub_name = self.interner.resolve(f.name).to_owned();
                    let js_name = self.def_name(f.def_id);
                    let val = self.lower_mod_value_prop(
                        f.def_id,
                        JsExpr::Ident(js_name),
                        is_public_mod,
                        out,
                    );
                    self.emit_mod_prop(&mod_name, pub_name, val, out);
                }
                TirItem::Const(c) if c.visibility == Visibility::Public => {
                    let pub_name = self.interner.resolve(c.name).to_owned();
                    let js_name = self.def_name(c.def_id);
                    self.emit_mod_prop(&mod_name, pub_name, JsExpr::Ident(js_name), out);
                }
                TirItem::Mod(sub_m) if sub_m.visibility == Visibility::Public => {
                    let pub_name = self.interner.resolve(sub_m.name).to_owned();
                    let js_name = self.def_name(sub_m.def_id);
                    self.emit_mod_prop(&mod_name, pub_name, JsExpr::Ident(js_name), out);
                }
                TirItem::ExternBlock(eb) => {
                    for ef in &eb.fns {
                        if ef.visibility == Visibility::Public {
                            let pub_name = self.interner.resolve(ef.name).to_owned();
                            let js_name = self.def_name(ef.def_id);
                            let val = self.lower_mod_value_prop(
                                ef.def_id,
                                JsExpr::Ident(js_name),
                                is_public_mod,
                                out,
                            );
                            self.emit_mod_prop(&mod_name, pub_name, val, out);
                        }
                    }
                }
                _ => {}
            }
        }

        let inline_reexps: Vec<_> = self
            .module
            .reexports
            .iter()
            .filter(|r| r.owner == ScopeOwner::InlineMod(m.def_id))
            .copied()
            .collect();
        for reexp in inline_reexps {
            let pub_name = self.interner.resolve(reexp.alias).to_owned();
            let val_expr = if reexp.is_namespace
                && let Some(tf) = reexp.from_file
                && let Some(spec) = self.ctx.file_import_paths.get(&tf).cloned()
            {
                JsExpr::Ident(self.imports.ensure_ns_import(&spec))
            } else {
                let target_expr = self.lower_def_ref_expr(reexp.target);
                self.lower_mod_value_prop(reexp.target, target_expr, is_public_mod, out)
            };
            self.emit_mod_prop(&mod_name, pub_name, val_expr, out);
        }
    }

    fn lower_mod_value_prop(
        &mut self,
        def_id: yuzu_ty::DefId,
        target_expr: JsExpr,
        is_public_mod: bool,
        out: &mut Vec<JsStmt>,
    ) -> JsExpr {
        if !is_public_mod {
            return target_expr;
        }
        let Some(&arity) = self.async_task_defs.get(&def_id) else {
            return target_expr;
        };
        if self.local_defs.contains(&def_id) && self.exported_async_internals.insert(def_id) {
            let local_name = self.def_name(def_id);
            out.push(JsStmt::ExportAlias {
                local: local_name,
                exported: async_internal_export_name(def_id),
            });
        }
        self.build_public_js_async_arrow(target_expr, arity)
    }

    fn emit_mod_prop(
        &mut self,
        mod_name: &str,
        pub_name: String,
        val: JsExpr,
        out: &mut Vec<JsStmt>,
    ) {
        if pub_name == "__proto__" {
            self.imports.use_runtime("$yuzuDefine");
            out.push(JsStmt::Expr(JsExpr::Call {
                callee: Box::new(JsExpr::Ident("$yuzuDefine".to_owned())),
                args: vec![
                    JsExpr::Ident(mod_name.to_owned()),
                    JsExpr::String("__proto__".to_owned()),
                    val,
                ],
            }));
        } else {
            out.push(JsStmt::AssignProp {
                object: mod_name.to_owned(),
                property: pub_name,
                value: val,
            });
        }
    }

    pub(super) fn emit_root_reexports(&mut self, out: &mut Vec<JsStmt>) {
        let root_reexps: Vec<_> = self
            .module
            .reexports
            .iter()
            .filter(|r| r.owner == ScopeOwner::File(self.module.file))
            .copied()
            .collect();

        for reexp in root_reexps {
            let exported = self.interner.resolve(reexp.alias).to_owned();
            if reexp.is_namespace
                && let Some(target_file) = reexp.from_file
                && let Some(spec) = self.ctx.file_import_paths.get(&target_file).cloned()
            {
                let alias = self.imports.ensure_ns_import(&spec);
                out.push(JsStmt::ExportAlias {
                    local: alias,
                    exported,
                });
                continue;
            }

            if let Some(&arity) = self.async_task_defs.get(&reexp.target) {
                let target_expr = self.lower_def_ref_expr(reexp.target);
                // If this file defines the re-exported async/Task function (e.g. inside a private
                // `mod`), also export `$yuzu_async_<id>` so cross-file Yuzu callers retain `$yuzuTask`.
                if self.local_defs.contains(&reexp.target)
                    && self.exported_async_internals.insert(reexp.target)
                {
                    let local_name = self.def_name(reexp.target);
                    out.push(JsStmt::ExportAlias {
                        local: local_name,
                        exported: async_internal_export_name(reexp.target),
                    });
                }
                let params: Vec<String> = (0..arity).map(|i| format!("$a{i}")).collect();
                self.emit_public_js_async_wrapper(reexp.target, exported, target_expr, params, out);
                continue;
            }

            let target_expr = self.lower_def_ref_expr(reexp.target);
            match target_expr {
                JsExpr::Ident(local) => {
                    out.push(JsStmt::ExportAlias { local, exported });
                }
                other => {
                    let tmp = self.imports.fresh_reexp_tmp();
                    out.push(JsStmt::VarDecl {
                        is_export: false,
                        is_const: true,
                        pat: JsPat::Ident(tmp.clone()),
                        init: Some(other),
                    });
                    out.push(JsStmt::ExportAlias {
                        local: tmp,
                        exported,
                    });
                }
            }
        }
    }

    pub(super) fn emit_extra_private_exports(&self, out: &mut Vec<JsStmt>) {
        for (def_id, alias) in &self.ctx.extra_private_exports {
            out.push(JsStmt::ExportAlias {
                local: self.def_name(*def_id),
                exported: alias.clone(),
            });
        }
    }
}
