//! Destination-Driven TIR-to-JS-AST lowering with pattern decision trees and multi-file ESM.

use yuzu_analysis::{AccessPath, DecisionTree, build_decision_tree};
use yuzu_base::{FileId, FxIndexMap, FxIndexSet, Interner, fx_index_map, fx_index_set};
use yuzu_hir::{Literal, Visibility};
use yuzu_ty::{
    DefId, ResolvedBinOp, ResolvedUnaryOp, ScopeOwner, TirExpr, TirExprKind, TirFn, TirItem,
    TirMatchArm, TirModule, TirPat, TirStmt,
};

use crate::ast::*;
use crate::hygiene::{HygieneScope, sanitize_ident};
use crate::printer::print_module;

/// How to access an item defined in another `.yuzu` file from the current `.mjs` output.
#[derive(Clone, Debug)]
pub struct ExternalDefAccess {
    /// Relative `.mjs` module specifier (e.g. `"./email.mjs"`, `"../domain/order.mjs"`).
    pub import_from: String,
    /// Exported root binding name in the target `.mjs` file.
    pub root_export: String,
    /// Optional nested member access path (e.g. `["parse"]` for `Email::parse`).
    pub member_chain: Vec<String>,
}

/// Cross-file and runtime path context passed to [`emit_module_with_context`].
#[derive(Clone, Debug)]
pub struct EmitContext {
    /// Relative prefix to `_std/` directory (e.g. `"./_std/"` or `"../_std/"`).
    pub std_import_prefix: String,
    /// Cross-file `DefId` access table for items defined in other files.
    pub external_defs: FxIndexMap<DefId, ExternalDefAccess>,
    /// Relative `.mjs` import specifier for each imported `FileId` (for `pub from ... use Mod;`).
    pub file_import_paths: FxIndexMap<FileId, String>,
}

impl Default for EmitContext {
    fn default() -> Self {
        Self {
            std_import_prefix: "./_std/".to_owned(),
            external_defs: fx_index_map(),
            file_import_paths: fx_index_map(),
        }
    }
}

/// Result of lowering and printing a [`TirModule`] to ES Module JavaScript.
#[derive(Clone, Debug)]
pub struct EmitOutput {
    pub code: String,
    pub needs_runtime: bool,
    pub needs_core: bool,
}

/// Emit readable ES Module JavaScript for a standalone [`TirModule`].
#[must_use]
pub fn emit_module(module: &TirModule, interner: &Interner) -> EmitOutput {
    emit_module_with_context(module, interner, &EmitContext::default())
}

/// Emit readable ES Module JavaScript for `module` with cross-file import context.
#[must_use]
pub fn emit_module_with_context(
    module: &TirModule,
    interner: &Interner,
    ctx: &EmitContext,
) -> EmitOutput {
    let mut emitter = Emitter {
        interner,
        ctx,
        module,
        def_names: fx_index_map(),
        runtime_imports: fx_index_set(),
        core_imports: fx_index_set(),
        named_imports: fx_index_map(),
        ns_imports: fx_index_map(),
        import_counter: 0,
        hygiene: HygieneScope::new(),
    };

    emitter.collect_def_names(&module.items, &[]);

    let mut stmts = Vec::new();
    emitter.emit_items(&module.items, &mut stmts, true);

    // Emit file-root `pub use` and `pub from "..." use ...` re-exports
    for reexp in &module.reexports {
        if reexp.owner != ScopeOwner::File(module.file) {
            continue;
        }
        let exported = emitter.interner.resolve(reexp.alias).to_owned();
        if reexp.is_namespace
            && let Some(target_file) = reexp.from_file
            && let Some(spec) = emitter.ctx.file_import_paths.get(&target_file).cloned()
        {
            let alias = emitter.ensure_ns_import(&spec);
            stmts.push(JsStmt::ExportAlias {
                local: alias,
                exported,
            });
            continue;
        }
        let target_expr = emitter.lower_def_ref_expr(reexp.target);
        match target_expr {
            JsExpr::Ident(local) => {
                stmts.push(JsStmt::ExportAlias { local, exported });
            }
            other => {
                let tmp = format!("$imp_reexp_{}", emitter.import_counter);
                emitter.import_counter += 1;
                stmts.push(JsStmt::VarDecl {
                    is_export: false,
                    is_const: true,
                    pat: JsPat::Ident(tmp.clone()),
                    init: Some(other),
                });
                stmts.push(JsStmt::ExportAlias {
                    local: tmp,
                    exported,
                });
            }
        }
    }

    let mut imports = Vec::new();
    if !emitter.runtime_imports.is_empty() {
        imports.push(JsImport {
            kind: JsImportKind::Named(
                emitter
                    .runtime_imports
                    .iter()
                    .map(|s| (s.clone(), s.clone()))
                    .collect(),
            ),
            from: format!("{}runtime.mjs", ctx.std_import_prefix),
        });
    }
    if !emitter.core_imports.is_empty() {
        imports.push(JsImport {
            kind: JsImportKind::Named(
                emitter
                    .core_imports
                    .iter()
                    .map(|s| (s.clone(), s.clone()))
                    .collect(),
            ),
            from: format!("{}core.mjs", ctx.std_import_prefix),
        });
    }
    for (spec, alias) in &emitter.ns_imports {
        imports.push(JsImport {
            kind: JsImportKind::Namespace(alias.clone()),
            from: spec.clone(),
        });
    }
    for (spec, pairs) in &emitter.named_imports {
        let specs: Vec<(String, String)> = pairs
            .iter()
            .map(|(orig, local)| (orig.clone(), local.clone()))
            .collect();
        imports.push(JsImport {
            kind: JsImportKind::Named(specs),
            from: spec.clone(),
        });
    }

    let needs_runtime = !emitter.runtime_imports.is_empty();
    let needs_core = !emitter.core_imports.is_empty();
    let code = print_module(&JsModule { imports, stmts });

    EmitOutput {
        code,
        needs_runtime,
        needs_core,
    }
}

#[derive(Clone, Debug)]
enum EmitTarget {
    Return,
    Assign(String),
    Discard,
}

struct Emitter<'a> {
    interner: &'a Interner,
    ctx: &'a EmitContext,
    module: &'a TirModule,
    def_names: FxIndexMap<DefId, String>,
    runtime_imports: FxIndexSet<String>,
    core_imports: FxIndexSet<String>,
    /// `import_from` -> (`root_export` -> `local_alias`)
    named_imports: FxIndexMap<String, FxIndexMap<String, String>>,
    /// `import_from` -> `namespace_alias`
    ns_imports: FxIndexMap<String, String>,
    import_counter: u32,
    hygiene: HygieneScope,
}

impl Emitter<'_> {
    fn ensure_named_import(&mut self, from: &str, exported: &str) -> String {
        let entry = self
            .named_imports
            .entry(from.to_owned())
            .or_insert_with(fx_index_map);
        if let Some(existing) = entry.get(exported) {
            return existing.clone();
        }
        let alias = format!("$imp_{}_{}", self.import_counter, sanitize_ident(exported));
        self.import_counter += 1;
        entry.insert(exported.to_owned(), alias.clone());
        alias
    }

    fn ensure_ns_import(&mut self, from: &str) -> String {
        if let Some(existing) = self.ns_imports.get(from) {
            return existing.clone();
        }
        let alias = format!("$imp_ns_{}", self.import_counter);
        self.import_counter += 1;
        self.ns_imports.insert(from.to_owned(), alias.clone());
        alias
    }

    fn lower_def_ref_expr(&mut self, did: DefId) -> JsExpr {
        if let Some(ext) = self.ctx.external_defs.get(&did).cloned() {
            let local_root = self.ensure_named_import(&ext.import_from, &ext.root_export);
            let mut expr = JsExpr::Ident(local_root);
            for prop in ext.member_chain {
                expr = JsExpr::Member {
                    object: Box::new(expr),
                    property: prop,
                };
            }
            return expr;
        }
        JsExpr::Ident(self.def_name(did))
    }

    fn collect_def_names(&mut self, items: &[TirItem], prefix: &[String]) {
        for item in items {
            match item {
                TirItem::Mod(m) => {
                    let seg = self.interner.resolve(m.name).to_owned();
                    let full = if prefix.is_empty() {
                        sanitize_ident(&seg)
                    } else {
                        format!("{}__{seg}", prefix.join("__"))
                    };
                    self.def_names.insert(m.def_id, full);
                    let mut next_prefix = prefix.to_vec();
                    next_prefix.push(seg);
                    self.collect_def_names(&m.items, &next_prefix);
                }
                TirItem::Fn(f) => {
                    let seg = self.interner.resolve(f.name).to_owned();
                    let full = if prefix.is_empty() {
                        sanitize_ident(&seg)
                    } else {
                        format!("{}__{seg}", prefix.join("__"))
                    };
                    self.def_names.insert(f.def_id, full);
                }
                TirItem::Const(c) => {
                    let seg = self.interner.resolve(c.name).to_owned();
                    let full = if prefix.is_empty() {
                        sanitize_ident(&seg)
                    } else {
                        format!("{}__{seg}", prefix.join("__"))
                    };
                    self.def_names.insert(c.def_id, full);
                }
            }
        }
    }

    fn emit_items(&mut self, items: &[TirItem], out: &mut Vec<JsStmt>, is_root: bool) {
        for item in items {
            match item {
                TirItem::Mod(m) => {
                    self.emit_items(&m.items, out, false);
                    let mut props = Vec::new();
                    for sub in &m.items {
                        match sub {
                            TirItem::Fn(f) if f.visibility == Visibility::Public => {
                                let pub_name = self.interner.resolve(f.name).to_owned();
                                let js_name = self.def_name(f.def_id);
                                props.push(JsObjProp::KeyValue(pub_name, JsExpr::Ident(js_name)));
                            }
                            TirItem::Const(c) if c.visibility == Visibility::Public => {
                                let pub_name = self.interner.resolve(c.name).to_owned();
                                let js_name = self.def_name(c.def_id);
                                props.push(JsObjProp::KeyValue(pub_name, JsExpr::Ident(js_name)));
                            }
                            TirItem::Mod(sub_m) if sub_m.visibility == Visibility::Public => {
                                let pub_name = self.interner.resolve(sub_m.name).to_owned();
                                let js_name = self.def_name(sub_m.def_id);
                                props.push(JsObjProp::KeyValue(pub_name, JsExpr::Ident(js_name)));
                            }
                            _ => {}
                        }
                    }
                    // Include `pub use` re-exports inside this inline `mod`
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
                            JsExpr::Ident(self.ensure_ns_import(&spec))
                        } else {
                            self.lower_def_ref_expr(reexp.target)
                        };
                        props.push(JsObjProp::KeyValue(pub_name, val_expr));
                    }

                    let raw_name = self.interner.resolve(m.name).to_owned();
                    let mod_name = self.def_name(m.def_id);
                    let direct_export =
                        is_root && m.visibility == Visibility::Public && raw_name == mod_name;
                    out.push(JsStmt::VarDecl {
                        is_export: direct_export,
                        is_const: true,
                        pat: JsPat::Ident(mod_name.clone()),
                        init: Some(JsExpr::Object(props)),
                    });
                    if is_root && m.visibility == Visibility::Public && raw_name != mod_name {
                        out.push(JsStmt::ExportAlias {
                            local: mod_name,
                            exported: raw_name,
                        });
                    }
                }
                TirItem::Const(c) => {
                    let fresh = self.new_fn_hygiene();
                    let prev_hygiene = std::mem::replace(&mut self.hygiene, fresh);
                    let mut init_stmts = Vec::new();
                    let val = self.lower_expr_to_value(&c.value, &mut init_stmts);
                    out.extend(init_stmts);
                    let raw_name = self.interner.resolve(c.name).to_owned();
                    let name = self.def_name(c.def_id);
                    let direct_export =
                        is_root && c.visibility == Visibility::Public && raw_name == name;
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
                    self.hygiene = prev_hygiene;
                }
                TirItem::Fn(f) => {
                    self.emit_fn(f, out, is_root);
                }
            }
        }
    }

    fn new_fn_hygiene(&self) -> HygieneScope {
        HygieneScope::with_reserved(self.def_names.values().map(String::as_str))
    }

    fn emit_fn(&mut self, f: &TirFn, out: &mut Vec<JsStmt>, is_root: bool) {
        let fresh = self.new_fn_hygiene();
        let prev_hygiene = std::mem::replace(&mut self.hygiene, fresh);
        let params: Vec<String> = f
            .params
            .iter()
            .map(|&(lid, sym, _)| self.hygiene.bind_local(lid, self.interner.resolve(sym)))
            .collect();
        let mut body = Vec::new();
        self.lower_expr_into(&f.body, &EmitTarget::Return, &mut body);
        let raw_name = self.interner.resolve(f.name).to_owned();
        let name = self.def_name(f.def_id);
        let direct_export = is_root && f.visibility == Visibility::Public && raw_name == name;
        out.push(JsStmt::FnDecl {
            is_export: direct_export,
            is_async: f.is_async,
            name: name.clone(),
            params,
            body,
        });
        if is_root && f.visibility == Visibility::Public && raw_name != name {
            out.push(JsStmt::ExportAlias {
                local: name,
                exported: raw_name,
            });
        }
        self.hygiene = prev_hygiene;
    }

    fn def_name(&self, id: DefId) -> String {
        self.def_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("$def_{}", id.0))
    }

    fn lower_expr_into(&mut self, expr: &TirExpr, target: &EmitTarget, out: &mut Vec<JsStmt>) {
        match &expr.kind {
            TirExprKind::Block { stmts, tail } => {
                for stmt in stmts {
                    self.lower_stmt(stmt, out);
                }
                if let Some(t) = tail {
                    self.lower_expr_into(t, target, out);
                } else {
                    match target {
                        EmitTarget::Return => out.push(JsStmt::Return(None)),
                        EmitTarget::Assign(var) => out.push(JsStmt::Assign {
                            target: var.clone(),
                            value: JsExpr::Undefined,
                        }),
                        EmitTarget::Discard => {}
                    }
                }
            }
            TirExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let cond_js = self.lower_expr_to_value(cond, out);
                if let Some(eb) = else_branch {
                    let mut then_body = Vec::new();
                    self.lower_expr_into(then_branch, target, &mut then_body);
                    let mut eb_stmts = Vec::new();
                    self.lower_expr_into(eb, target, &mut eb_stmts);
                    out.push(JsStmt::If {
                        cond: cond_js,
                        then_body,
                        else_body: Some(eb_stmts),
                    });
                } else {
                    // `if` without `else` always has type `Unit` (`undefined`)
                    let mut then_body = Vec::new();
                    self.lower_expr_into(then_branch, &EmitTarget::Discard, &mut then_body);
                    out.push(JsStmt::If {
                        cond: cond_js,
                        then_body,
                        else_body: None,
                    });
                    match target {
                        EmitTarget::Return => out.push(JsStmt::Return(None)),
                        EmitTarget::Assign(var) => out.push(JsStmt::Assign {
                            target: var.clone(),
                            value: JsExpr::Undefined,
                        }),
                        EmitTarget::Discard => {}
                    }
                }
            }
            TirExprKind::Match {
                scrutinee, arms, ..
            } => {
                let scrut_val = self.lower_expr_to_value(scrutinee, out);
                let scrut_var = self.hygiene.fresh_temp();
                out.push(JsStmt::VarDecl {
                    is_export: false,
                    is_const: true,
                    pat: JsPat::Ident(scrut_var.clone()),
                    init: Some(scrut_val),
                });
                let tree = build_decision_tree(arms);
                let allow_switch = !arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(expr_contains_outer_break)
                        || expr_contains_outer_break(&a.body)
                });
                self.lower_decision_tree(&tree, &scrut_var, arms, target, allow_switch, out);
            }
            _ => {
                let val = self.lower_expr_to_value(expr, out);
                match target {
                    EmitTarget::Return => out.push(JsStmt::Return(Some(val))),
                    EmitTarget::Assign(var) => out.push(JsStmt::Assign {
                        target: var.clone(),
                        value: val,
                    }),
                    EmitTarget::Discard => {
                        if !matches!(val, JsExpr::Undefined) {
                            out.push(JsStmt::Expr(val));
                        }
                    }
                }
            }
        }
    }

    fn lower_access_path(&self, scrut_var: &str, path: &AccessPath) -> JsExpr {
        match path {
            AccessPath::Root => JsExpr::Ident(scrut_var.to_owned()),
            AccessPath::Field(base, field) => JsExpr::Member {
                object: Box::new(self.lower_access_path(scrut_var, base)),
                property: self.interner.resolve(*field).to_owned(),
            },
            AccessPath::TupleIndex(base, idx) => JsExpr::Index {
                object: Box::new(self.lower_access_path(scrut_var, base)),
                index: Box::new(JsExpr::Number(idx.to_string())),
            },
            AccessPath::VariantValue(base) => JsExpr::Member {
                object: Box::new(self.lower_access_path(scrut_var, base)),
                property: "value".to_owned(),
            },
        }
    }

    fn lower_literal(&self, lit: &Literal) -> JsExpr {
        match lit {
            Literal::Unit => JsExpr::Undefined,
            Literal::Bool(b) => JsExpr::Bool(*b),
            Literal::Int(n) => JsExpr::Number(n.to_string()),
            Literal::Float(f) => JsExpr::Number(f.to_string()),
            Literal::BigInt(raw) => JsExpr::BigInt(raw.clone()),
            Literal::String(s) => JsExpr::String(s.clone()),
        }
    }

    fn lower_decision_tree(
        &mut self,
        tree: &DecisionTree,
        scrut_var: &str,
        arms: &[TirMatchArm],
        target: &EmitTarget,
        allow_switch: bool,
        out: &mut Vec<JsStmt>,
    ) {
        match tree {
            DecisionTree::Fail => {}
            DecisionTree::Leaf {
                arm_index,
                bindings,
                has_guard,
                fallback,
            } => {
                let arm = &arms[*arm_index];
                let saved_locals = self.hygiene.snapshot_locals();
                let mut leaf_stmts = Vec::new();
                for (lid, sym, path) in bindings {
                    let rhs = self.lower_access_path(scrut_var, path);
                    let js_name = self.hygiene.bind_local(*lid, self.interner.resolve(*sym));
                    leaf_stmts.push(JsStmt::VarDecl {
                        is_export: false,
                        is_const: true,
                        pat: JsPat::Ident(js_name),
                        init: Some(rhs),
                    });
                }

                if *has_guard && let Some(guard_expr) = &arm.guard {
                    let cond = self.lower_expr_to_value(guard_expr, &mut leaf_stmts);
                    let mut then_body = Vec::new();
                    self.lower_expr_into(&arm.body, target, &mut then_body);
                    self.hygiene.restore_locals(saved_locals);

                    let else_body = fallback.as_deref().map(|fb| {
                        let mut fb_stmts = Vec::new();
                        self.lower_decision_tree(
                            fb,
                            scrut_var,
                            arms,
                            target,
                            allow_switch,
                            &mut fb_stmts,
                        );
                        fb_stmts
                    });
                    leaf_stmts.push(JsStmt::If {
                        cond,
                        then_body,
                        else_body,
                    });
                    out.extend(leaf_stmts);
                } else {
                    self.lower_expr_into(&arm.body, target, &mut leaf_stmts);
                    self.hygiene.restore_locals(saved_locals);
                    out.extend(leaf_stmts);
                }
            }
            DecisionTree::SwitchTag {
                path,
                cases,
                default,
            } => {
                let discr = JsExpr::Member {
                    object: Box::new(self.lower_access_path(scrut_var, path)),
                    property: "type".to_owned(),
                };
                if allow_switch && cases.len() >= 3 {
                    let mut js_cases =
                        Vec::with_capacity(cases.len() + usize::from(default.is_some()));
                    for (tag, subtree) in cases {
                        let mut body = Vec::new();
                        self.lower_decision_tree(
                            subtree,
                            scrut_var,
                            arms,
                            target,
                            allow_switch,
                            &mut body,
                        );
                        if !matches!(body.last(), Some(JsStmt::Return(_))) {
                            body.push(JsStmt::Break);
                        }
                        js_cases.push((
                            Some(JsExpr::String(self.interner.resolve(*tag).to_owned())),
                            body,
                        ));
                    }
                    if let Some(def_tree) = default {
                        let mut body = Vec::new();
                        self.lower_decision_tree(
                            def_tree,
                            scrut_var,
                            arms,
                            target,
                            allow_switch,
                            &mut body,
                        );
                        if !matches!(body.last(), Some(JsStmt::Return(_))) {
                            body.push(JsStmt::Break);
                        }
                        js_cases.push((None, body));
                    }
                    out.push(JsStmt::Switch {
                        discr,
                        cases: js_cases,
                    });
                } else {
                    let mut current_else: Option<Vec<JsStmt>> =
                        default.as_deref().map(|def_tree| {
                            let mut body = Vec::new();
                            self.lower_decision_tree(
                                def_tree,
                                scrut_var,
                                arms,
                                target,
                                allow_switch,
                                &mut body,
                            );
                            body
                        });
                    for (tag, subtree) in cases.iter().rev() {
                        let cond = JsExpr::Binary {
                            op: "===",
                            lhs: Box::new(discr.clone()),
                            rhs: Box::new(JsExpr::String(self.interner.resolve(*tag).to_owned())),
                        };
                        let mut then_body = Vec::new();
                        self.lower_decision_tree(
                            subtree,
                            scrut_var,
                            arms,
                            target,
                            allow_switch,
                            &mut then_body,
                        );
                        let if_stmt = JsStmt::If {
                            cond,
                            then_body,
                            else_body: current_else,
                        };
                        current_else = Some(vec![if_stmt]);
                    }
                    if let Some(chain) = current_else {
                        out.extend(chain);
                    }
                }
            }
            DecisionTree::SwitchLiteral {
                path,
                cases,
                default,
            } => {
                let target_expr = self.lower_access_path(scrut_var, path);
                let mut current_else: Option<Vec<JsStmt>> = default.as_deref().map(|def_tree| {
                    let mut body = Vec::new();
                    self.lower_decision_tree(
                        def_tree,
                        scrut_var,
                        arms,
                        target,
                        allow_switch,
                        &mut body,
                    );
                    body
                });
                for (lit, subtree) in cases.iter().rev() {
                    let cond = JsExpr::Binary {
                        op: "===",
                        lhs: Box::new(target_expr.clone()),
                        rhs: Box::new(self.lower_literal(lit)),
                    };
                    let mut then_body = Vec::new();
                    self.lower_decision_tree(
                        subtree,
                        scrut_var,
                        arms,
                        target,
                        allow_switch,
                        &mut then_body,
                    );
                    let if_stmt = JsStmt::If {
                        cond,
                        then_body,
                        else_body: current_else,
                    };
                    current_else = Some(vec![if_stmt]);
                }
                if let Some(chain) = current_else {
                    out.extend(chain);
                }
            }
        }
    }

    fn lower_expr_to_value(&mut self, expr: &TirExpr, stmts: &mut Vec<JsStmt>) -> JsExpr {
        match &expr.kind {
            TirExprKind::Literal(lit) => self.lower_literal(lit),
            TirExprKind::Local(lid) => JsExpr::Ident(self.hygiene.get_local(*lid)),
            TirExprKind::DefRef(did) => self.lower_def_ref_expr(*did),
            TirExprKind::StdBuiltin(builtin) => {
                let sym = builtin.js_export_name().to_owned();
                self.core_imports.insert(sym.clone());
                JsExpr::Ident(sym)
            }
            TirExprKind::Variant { tag, payload } => {
                let mut props = vec![JsObjProp::KeyValue(
                    "type".to_owned(),
                    JsExpr::String(self.interner.resolve(*tag).to_owned()),
                )];
                if let Some(p) = payload {
                    let val = self.lower_expr_to_value(p, stmts);
                    props.push(JsObjProp::KeyValue("value".to_owned(), val));
                }
                JsExpr::Object(props)
            }
            TirExprKind::Tuple(elems) | TirExprKind::Array(elems) => {
                let items = elems
                    .iter()
                    .map(|e| JsArrayElem::Expr(self.lower_expr_to_value(e, stmts)))
                    .collect();
                JsExpr::Array(items)
            }
            TirExprKind::Record { spread, fields } => {
                let mut props = Vec::new();
                if let Some(sp) = spread {
                    props.push(JsObjProp::Spread(self.lower_expr_to_value(sp, stmts)));
                }
                for (name, val) in fields {
                    let key = self.interner.resolve(*name).to_owned();
                    let v = self.lower_expr_to_value(val, stmts);
                    props.push(JsObjProp::KeyValue(key, v));
                }
                JsExpr::Object(props)
            }
            TirExprKind::Field { base, field } => {
                let obj = self.lower_expr_to_value(base, stmts);
                JsExpr::Member {
                    object: Box::new(obj),
                    property: self.interner.resolve(*field).to_owned(),
                }
            }
            TirExprKind::Unary { op, expr } => {
                let inner = self.lower_expr_to_value(expr, stmts);
                let js_op = match op {
                    ResolvedUnaryOp::BoolNot => "!",
                    ResolvedUnaryOp::IntNeg
                    | ResolvedUnaryOp::FloatNeg
                    | ResolvedUnaryOp::BigIntNeg => "-",
                };
                JsExpr::Unary {
                    op: js_op,
                    expr: Box::new(inner),
                }
            }
            TirExprKind::Binary { op, lhs, rhs } => {
                if matches!(op, ResolvedBinOp::BoolAnd | ResolvedBinOp::BoolOr) {
                    let l = self.lower_expr_to_value(lhs, stmts);
                    let mut rhs_stmts = Vec::new();
                    let r = self.lower_expr_to_value(rhs, &mut rhs_stmts);
                    if rhs_stmts.is_empty() {
                        let js_op = if *op == ResolvedBinOp::BoolAnd {
                            "&&"
                        } else {
                            "||"
                        };
                        return JsExpr::Binary {
                            op: js_op,
                            lhs: Box::new(l),
                            rhs: Box::new(r),
                        };
                    }
                    let tmp = self.hygiene.fresh_temp();
                    stmts.push(JsStmt::VarDecl {
                        is_export: false,
                        is_const: false,
                        pat: JsPat::Ident(tmp.clone()),
                        init: Some(l),
                    });
                    let cond = if *op == ResolvedBinOp::BoolAnd {
                        JsExpr::Ident(tmp.clone())
                    } else {
                        JsExpr::Unary {
                            op: "!",
                            expr: Box::new(JsExpr::Ident(tmp.clone())),
                        }
                    };
                    rhs_stmts.push(JsStmt::Assign {
                        target: tmp.clone(),
                        value: r,
                    });
                    stmts.push(JsStmt::If {
                        cond,
                        then_body: rhs_stmts,
                        else_body: None,
                    });
                    return JsExpr::Ident(tmp);
                }
                let l = self.lower_expr_to_value(lhs, stmts);
                let r = self.lower_expr_to_value(rhs, stmts);
                match op {
                    ResolvedBinOp::ArrayConcat => {
                        JsExpr::Array(vec![JsArrayElem::Spread(l), JsArrayElem::Spread(r)])
                    }
                    ResolvedBinOp::StructEq => {
                        self.runtime_imports.insert("$yuzuEq".to_owned());
                        JsExpr::Call {
                            callee: Box::new(JsExpr::Ident("$yuzuEq".to_owned())),
                            args: vec![l, r],
                        }
                    }
                    ResolvedBinOp::StructNeq => {
                        self.runtime_imports.insert("$yuzuEq".to_owned());
                        JsExpr::Unary {
                            op: "!",
                            expr: Box::new(JsExpr::Call {
                                callee: Box::new(JsExpr::Ident("$yuzuEq".to_owned())),
                                args: vec![l, r],
                            }),
                        }
                    }
                    _ => {
                        let js_op = match op {
                            ResolvedBinOp::IntAdd
                            | ResolvedBinOp::FloatAdd
                            | ResolvedBinOp::BigIntAdd
                            | ResolvedBinOp::StrConcat => "+",
                            ResolvedBinOp::IntSub
                            | ResolvedBinOp::FloatSub
                            | ResolvedBinOp::BigIntSub => "-",
                            ResolvedBinOp::IntMul
                            | ResolvedBinOp::FloatMul
                            | ResolvedBinOp::BigIntMul => "*",
                            ResolvedBinOp::FloatDiv => "/",
                            ResolvedBinOp::PrimEq => "===",
                            ResolvedBinOp::PrimNeq => "!==",
                            ResolvedBinOp::Lt => "<",
                            ResolvedBinOp::LtEq => "<=",
                            ResolvedBinOp::Gt => ">",
                            ResolvedBinOp::GtEq => ">=",
                            ResolvedBinOp::BoolAnd => "&&",
                            ResolvedBinOp::BoolOr => "||",
                            ResolvedBinOp::ArrayConcat
                            | ResolvedBinOp::StructEq
                            | ResolvedBinOp::StructNeq => "===",
                        };
                        JsExpr::Binary {
                            op: js_op,
                            lhs: Box::new(l),
                            rhs: Box::new(r),
                        }
                    }
                }
            }
            TirExprKind::Call { callee, args } => {
                let c = self.lower_expr_to_value(callee, stmts);
                let js_args = args
                    .iter()
                    .map(|a| self.lower_expr_to_value(a, stmts))
                    .collect();
                JsExpr::Call {
                    callee: Box::new(c),
                    args: js_args,
                }
            }
            TirExprKind::Closure {
                is_async,
                params,
                body,
            } => {
                let js_params: Vec<String> = params
                    .iter()
                    .map(|&(lid, sym, _)| self.hygiene.bind_local(lid, self.interner.resolve(sym)))
                    .collect();
                let mut js_body = Vec::new();
                self.lower_expr_into(body, &EmitTarget::Return, &mut js_body);
                JsExpr::Arrow {
                    is_async: *is_async,
                    params: js_params,
                    body: js_body,
                }
            }
            TirExprKind::Block { .. } | TirExprKind::If { .. } | TirExprKind::Match { .. } => {
                let tmp = self.hygiene.fresh_temp();
                stmts.push(JsStmt::VarDecl {
                    is_export: false,
                    is_const: false,
                    pat: JsPat::Ident(tmp.clone()),
                    init: None,
                });
                self.lower_expr_into(expr, &EmitTarget::Assign(tmp.clone()), stmts);
                JsExpr::Ident(tmp)
            }
            TirExprKind::Error => JsExpr::Undefined,
        }
    }

    fn lower_stmt(&mut self, stmt: &TirStmt, out: &mut Vec<JsStmt>) {
        match stmt {
            TirStmt::Let { is_mut, pat, value } => {
                if let TirPat::Ident(lid, sym) = pat
                    && matches!(
                        value.kind,
                        TirExprKind::If { .. }
                            | TirExprKind::Block { .. }
                            | TirExprKind::Match { .. }
                    )
                {
                    let name = self.hygiene.bind_local(*lid, self.interner.resolve(*sym));
                    out.push(JsStmt::VarDecl {
                        is_export: false,
                        is_const: false,
                        pat: JsPat::Ident(name.clone()),
                        init: None,
                    });
                    self.lower_expr_into(value, &EmitTarget::Assign(name), out);
                    return;
                }
                let val = self.lower_expr_to_value(value, out);
                let js_pat = self.lower_pat(pat);
                out.push(JsStmt::VarDecl {
                    is_export: false,
                    is_const: !is_mut,
                    pat: js_pat,
                    init: Some(val),
                });
            }
            TirStmt::Assign { target, value } => {
                let val = self.lower_expr_to_value(value, out);
                let name = self.hygiene.get_local(*target);
                out.push(JsStmt::Assign {
                    target: name,
                    value: val,
                });
            }
            TirStmt::For { pat, iter, body } => {
                let iter_js = self.lower_expr_to_value(iter, out);
                let pat_js = self.lower_pat(pat);
                let mut body_stmts = Vec::new();
                self.lower_expr_into(body, &EmitTarget::Discard, &mut body_stmts);
                out.push(JsStmt::ForOf {
                    pat: pat_js,
                    iter: iter_js,
                    body: body_stmts,
                });
            }
            TirStmt::While { cond, body } => {
                let mut cond_prelude = Vec::new();
                let cond_js = self.lower_expr_to_value(cond, &mut cond_prelude);
                let mut body_stmts = Vec::new();
                self.lower_expr_into(body, &EmitTarget::Discard, &mut body_stmts);
                if cond_prelude.is_empty() {
                    out.push(JsStmt::While {
                        cond: cond_js,
                        body: body_stmts,
                    });
                } else {
                    let mut loop_body = cond_prelude;
                    loop_body.push(JsStmt::If {
                        cond: JsExpr::Unary {
                            op: "!",
                            expr: Box::new(cond_js),
                        },
                        then_body: vec![JsStmt::Break],
                        else_body: None,
                    });
                    loop_body.extend(body_stmts);
                    out.push(JsStmt::While {
                        cond: JsExpr::Bool(true),
                        body: loop_body,
                    });
                }
            }
            TirStmt::Return(expr) => {
                if let Some(e) = expr {
                    self.lower_expr_into(e, &EmitTarget::Return, out);
                } else {
                    out.push(JsStmt::Return(None));
                }
            }
            TirStmt::Break => out.push(JsStmt::Break),
            TirStmt::Continue => out.push(JsStmt::Continue),
            TirStmt::Expr(e) => self.lower_expr_into(e, &EmitTarget::Discard, out),
        }
    }

    fn lower_pat(&mut self, pat: &TirPat) -> JsPat {
        match pat {
            TirPat::Wildcard | TirPat::Literal(_) | TirPat::Variant { .. } | TirPat::Or(_) => {
                JsPat::Ident(self.hygiene.fresh_temp())
            }
            TirPat::Ident(lid, sym) => {
                JsPat::Ident(self.hygiene.bind_local(*lid, self.interner.resolve(*sym)))
            }
            TirPat::Tuple(elems) => JsPat::Array(elems.iter().map(|p| self.lower_pat(p)).collect()),
            TirPat::Record { fields, .. } => JsPat::Object(
                fields
                    .iter()
                    .map(|(k, p)| (self.interner.resolve(*k).to_owned(), self.lower_pat(p)))
                    .collect(),
            ),
        }
    }
}

/// Detect whether `expr` contains a `break` targeting an enclosing loop (outside any inner loop).
/// If so, JS `switch` must not be used because `break` inside `switch` exits the `switch`, not the loop.
fn expr_contains_outer_break(expr: &TirExpr) -> bool {
    match &expr.kind {
        TirExprKind::Variant { payload, .. } => {
            payload.as_deref().is_some_and(expr_contains_outer_break)
        }
        TirExprKind::Record { spread, fields } => {
            spread.as_deref().is_some_and(expr_contains_outer_break)
                || fields.iter().any(|(_, v)| expr_contains_outer_break(v))
        }
        TirExprKind::Array(xs) | TirExprKind::Tuple(xs) => xs.iter().any(expr_contains_outer_break),
        TirExprKind::Unary { expr: inner, .. } => expr_contains_outer_break(inner),
        TirExprKind::Binary { lhs, rhs, .. } => {
            expr_contains_outer_break(lhs) || expr_contains_outer_break(rhs)
        }
        TirExprKind::Field { base, .. } => expr_contains_outer_break(base),
        TirExprKind::Call { callee, args } => {
            expr_contains_outer_break(callee) || args.iter().any(expr_contains_outer_break)
        }
        TirExprKind::Block { stmts, tail } => {
            stmts.iter().any(stmt_contains_outer_break)
                || tail.as_deref().is_some_and(expr_contains_outer_break)
        }
        TirExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_contains_outer_break(cond)
                || expr_contains_outer_break(then_branch)
                || else_branch
                    .as_deref()
                    .is_some_and(expr_contains_outer_break)
        }
        TirExprKind::Match {
            scrutinee, arms, ..
        } => {
            expr_contains_outer_break(scrutinee)
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(expr_contains_outer_break)
                        || expr_contains_outer_break(&a.body)
                })
        }
        TirExprKind::Closure { .. }
        | TirExprKind::Literal(_)
        | TirExprKind::Local(_)
        | TirExprKind::DefRef(_)
        | TirExprKind::StdBuiltin(_)
        | TirExprKind::Error => false,
    }
}

fn stmt_contains_outer_break(stmt: &TirStmt) -> bool {
    match stmt {
        TirStmt::Break => true,
        TirStmt::For { .. } | TirStmt::While { .. } => false,
        TirStmt::Let { value, .. } | TirStmt::Assign { value, .. } | TirStmt::Expr(value) => {
            expr_contains_outer_break(value)
        }
        TirStmt::Return(e) => e.as_ref().is_some_and(expr_contains_outer_break),
        TirStmt::Continue => false,
    }
}
