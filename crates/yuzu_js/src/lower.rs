//! Destination-Driven TIR-to-JS-AST lowering with pattern decision trees and multi-file ESM.

use yuzu_analysis::{AccessPath, DecisionTree, build_decision_tree};
use yuzu_base::{FileId, FxIndexMap, FxIndexSet, Interner, fx_index_map, fx_index_set};
use yuzu_hir::{Literal, Visibility};
use yuzu_ty::{
    DefId, EffectAbi, FnParamAdapt, FnReturnAdapt, ResolvedBinOp, ResolvedUnaryOp, ScopeOwner,
    StdRuntimeFile, TirConst, TirExpr, TirExprKind, TirExternBlock, TirFn, TirItem, TirMatchArm,
    TirMod, TirModule, TirPat, TirStmt, TyInterner, analyze_module_consts,
};

use crate::ast::*;
use crate::extern_abi::{ExternThrowPassThrough, extern_returns_task, plan_extern_fn};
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
    pub needs_async: bool,
    pub needs_json: bool,
}

/// Emit readable ES Module JavaScript for a standalone [`TirModule`].
#[must_use]
pub fn emit_module(module: &TirModule, tys: &mut TyInterner, interner: &Interner) -> EmitOutput {
    emit_module_with_context(module, tys, interner, &EmitContext::default())
}

/// Emit readable ES Module JavaScript for `module` with cross-file import context.
#[must_use]
pub fn emit_module_with_context(
    module: &TirModule,
    tys: &mut TyInterner,
    interner: &Interner,
    ctx: &EmitContext,
) -> EmitOutput {
    let mut emitter = Emitter {
        tys,
        interner,
        ctx,
        module,
        def_names: fx_index_map(),
        runtime_imports: fx_index_set(),
        core_imports: fx_index_set(),
        async_imports: fx_index_set(),
        json_imports: fx_index_set(),
        named_imports: fx_index_map(),
        ns_imports: fx_index_map(),
        import_counter: 0,
        hygiene: HygieneScope::new(),
        active_ctx: Vec::new(),
        loop_stack: Vec::new(),
        loop_label_counter: 0,
        in_while_cond: 0,
        in_async_fn: false,
    };

    emitter.collect_all_def_names(&module.items);
    // Top-level `const` initializers emit into the shared JS module scope, so seed the
    // module-level hygiene scope once with all top-level `def_names` and reuse it across
    // all `TirItem::Const` items to prevent `$tmp0` / local redeclaration collisions.
    emitter.hygiene = emitter.new_fn_hygiene();

    let mut stmts = Vec::new();
    // 3-phase module emission:
    // 1. All hoisted `function` declarations & `extern` wrappers (ready for any `const` init).
    // 2. All `const` declarations topologically sorted by eager initializer dependencies (no TDZ).
    // 3. Inline `mod` namespace objects bottom-up (referencing already-initialized fns & consts).
    emitter.emit_fns_and_externs(&module.items, &mut stmts, true);
    emitter.emit_consts_topologically(&module.items, &mut stmts);
    emitter.emit_mod_objects(&module.items, &mut stmts, true);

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
    if !emitter.async_imports.is_empty() {
        imports.push(JsImport {
            kind: JsImportKind::Named(
                emitter
                    .async_imports
                    .iter()
                    .map(|s| (s.clone(), s.clone()))
                    .collect(),
            ),
            from: format!("{}async.mjs", ctx.std_import_prefix),
        });
    }
    if !emitter.json_imports.is_empty() {
        imports.push(JsImport {
            kind: JsImportKind::Named(
                emitter
                    .json_imports
                    .iter()
                    .map(|s| (s.clone(), s.clone()))
                    .collect(),
            ),
            from: format!("{}json_bridge.mjs", ctx.std_import_prefix),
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

    let needs_runtime = !emitter.runtime_imports.is_empty() || !emitter.json_imports.is_empty();
    let needs_core = !emitter.core_imports.is_empty();
    let needs_async = !emitter.async_imports.is_empty();
    let needs_json = !emitter.json_imports.is_empty();
    let code = print_module(&JsModule { imports, stmts });

    EmitOutput {
        code,
        needs_runtime,
        needs_core,
        needs_async,
        needs_json,
    }
}

#[derive(Clone, Debug)]
enum EmitTarget {
    Return,
    Assign(String),
    Discard,
}

struct DecisionLowerCtx<'a> {
    scrut_var: &'a str,
    arms: &'a [TirMatchArm],
    target: &'a EmitTarget,
    allow_switch: bool,
    on_fail_rethrow: Option<&'a str>,
}

#[derive(Clone, Debug)]
struct LoopTarget {
    label: String,
    used: bool,
}

struct Emitter<'a> {
    tys: &'a mut TyInterner,
    interner: &'a Interner,
    ctx: &'a EmitContext,
    module: &'a TirModule,
    def_names: FxIndexMap<DefId, String>,
    runtime_imports: FxIndexSet<String>,
    core_imports: FxIndexSet<String>,
    async_imports: FxIndexSet<String>,
    json_imports: FxIndexSet<String>,
    /// `import_from` -> (`root_export` -> `local_alias`)
    named_imports: FxIndexMap<String, FxIndexMap<String, String>>,
    /// `import_from` -> `namespace_alias`
    ns_imports: FxIndexMap<String, String>,
    import_counter: u32,
    hygiene: HygieneScope,
    active_ctx: Vec<String>,
    /// Active enclosing JS loops for the current function/block (used to emit labeled
    /// `break`/`continue` when a nested `while` condition breaks/continues an outer loop).
    loop_stack: Vec<LoopTarget>,
    loop_label_counter: u32,
    /// Non-zero while lowering a `while` condition (which may be emitted inside a synthetic
    /// `while (true)` and therefore needs labeled jumps to reach enclosing loops).
    in_while_cond: u32,
    /// `true` while lowering the body of an `async fn` or `async` closure so `return` statements
    /// box values with `$yuzuBox(...)` to prevent ECMAScript Promise/Thenable assimilation.
    in_async_fn: bool,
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

    fn alloc_unique_def_name(used: &mut FxIndexSet<String>, base: String) -> String {
        if used.insert(base.clone()) {
            return base;
        }
        let mut idx = 1u32;
        loop {
            let candidate = format!("{base}${idx}");
            if used.insert(candidate.clone()) {
                return candidate;
            }
            idx += 1;
        }
    }

    /// Assign unique JS identifiers for every definition in the module:
    /// Pass 1 reserves clean names for root-level declarations so public exports stay stable;
    /// Pass 2 mangles nested inline `mod` items (`A__b`) and disambiguates any collision (`A__b$1`).
    fn collect_all_def_names(&mut self, root_items: &[TirItem]) {
        let mut used = fx_index_set();
        // Pass 1: root-level items
        for item in root_items {
            match item {
                TirItem::Mod(m) => {
                    let seg = sanitize_ident(self.interner.resolve(m.name));
                    let name = Self::alloc_unique_def_name(&mut used, seg);
                    self.def_names.insert(m.def_id, name);
                }
                TirItem::Fn(f) => {
                    let seg = sanitize_ident(self.interner.resolve(f.name));
                    if f.visibility == Visibility::Public && f.is_async {
                        used.insert(seg);
                        let internal = Self::alloc_unique_def_name(
                            &mut used,
                            format!("$yuzu_async_{}", f.def_id.0),
                        );
                        self.def_names.insert(f.def_id, internal);
                    } else {
                        let name = Self::alloc_unique_def_name(&mut used, seg);
                        self.def_names.insert(f.def_id, name);
                    }
                }
                TirItem::Const(c) => {
                    let seg = sanitize_ident(self.interner.resolve(c.name));
                    let name = Self::alloc_unique_def_name(&mut used, seg);
                    self.def_names.insert(c.def_id, name);
                }
                TirItem::ExternBlock(eb) => {
                    for ef in &eb.fns {
                        let seg = sanitize_ident(self.interner.resolve(ef.name));
                        if ef.visibility == Visibility::Public
                            && (ef.is_async || extern_returns_task(ef, self.tys))
                        {
                            used.insert(seg);
                            let internal = Self::alloc_unique_def_name(
                                &mut used,
                                format!("$yuzu_async_{}", ef.def_id.0),
                            );
                            self.def_names.insert(ef.def_id, internal);
                        } else {
                            let name = Self::alloc_unique_def_name(&mut used, seg);
                            self.def_names.insert(ef.def_id, name);
                        }
                    }
                }
            }
        }
        // Pass 2: nested inline `mod` items
        for item in root_items {
            if let TirItem::Mod(m) = item {
                let seg = self.interner.resolve(m.name).to_owned();
                self.collect_nested_def_names(&m.items, &[seg], &mut used);
            }
        }
    }

    fn collect_nested_def_names(
        &mut self,
        items: &[TirItem],
        prefix: &[String],
        used: &mut FxIndexSet<String>,
    ) {
        for item in items {
            match item {
                TirItem::Mod(m) => {
                    let seg = self.interner.resolve(m.name).to_owned();
                    let base = sanitize_ident(&format!("{}__{seg}", prefix.join("__")));
                    let name = Self::alloc_unique_def_name(used, base);
                    self.def_names.insert(m.def_id, name);
                    let mut next_prefix = prefix.to_vec();
                    next_prefix.push(seg);
                    self.collect_nested_def_names(&m.items, &next_prefix, used);
                }
                TirItem::Fn(f) => {
                    let seg = self.interner.resolve(f.name).to_owned();
                    let base = sanitize_ident(&format!("{}__{seg}", prefix.join("__")));
                    let name = Self::alloc_unique_def_name(used, base);
                    self.def_names.insert(f.def_id, name);
                }
                TirItem::Const(c) => {
                    let seg = self.interner.resolve(c.name).to_owned();
                    let base = sanitize_ident(&format!("{}__{seg}", prefix.join("__")));
                    let name = Self::alloc_unique_def_name(used, base);
                    self.def_names.insert(c.def_id, name);
                }
                TirItem::ExternBlock(eb) => {
                    for ef in &eb.fns {
                        let seg = self.interner.resolve(ef.name).to_owned();
                        let base = sanitize_ident(&format!("{}__{seg}", prefix.join("__")));
                        let name = Self::alloc_unique_def_name(used, base);
                        self.def_names.insert(ef.def_id, name);
                    }
                }
            }
        }
    }

    fn emit_fns_and_externs(&mut self, items: &[TirItem], out: &mut Vec<JsStmt>, is_root: bool) {
        for item in items {
            match item {
                TirItem::Mod(m) => self.emit_fns_and_externs(&m.items, out, false),
                TirItem::Fn(f) => self.emit_fn(f, out, is_root),
                TirItem::ExternBlock(eb) => self.emit_extern_block(eb, out, is_root),
                TirItem::Const(_) => {}
            }
        }
    }

    fn emit_consts_topologically(&mut self, items: &[TirItem], out: &mut Vec<JsStmt>) {
        let order = analyze_module_consts(items);
        for (c, is_root) in order.ordered {
            self.emit_const(c, out, is_root);
        }
    }

    fn emit_const(&mut self, c: &TirConst, out: &mut Vec<JsStmt>, is_root: bool) {
        let prev_ctx = std::mem::take(&mut self.active_ctx);
        let prev_loops = std::mem::take(&mut self.loop_stack);
        let prev_in_cond = std::mem::replace(&mut self.in_while_cond, 0);
        let mut init_stmts = Vec::new();
        let val = self.lower_expr_to_value(&c.value, &mut init_stmts);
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
        self.active_ctx = prev_ctx;
        self.loop_stack = prev_loops;
        self.in_while_cond = prev_in_cond;
        self.hygiene.restore_locals(fx_index_map());
    }

    /// Emit all inline `mod` namespace objects in two sub-phases so forward `pub use B;`,
    /// parent `pub use A;`, and mutually cyclic `pub use` between inline `mod`s never hit
    /// a JavaScript TDZ `ReferenceError`:
    /// 3a. Declare empty shell objects (`export const A = {};`) for every inline `mod`.
    /// 3b. Populate each module's properties via direct member assignment (`JsStmt::AssignProp`),
    ///     using `$yuzuDefine` for `"__proto__"` to avoid prototype mutation and `Object` shadowing.
    fn emit_mod_objects(&mut self, items: &[TirItem], out: &mut Vec<JsStmt>, is_root: bool) {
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
        let mut emit_prop =
            |pub_name: String, val: JsExpr, runtime_imports: &mut FxIndexSet<String>| {
                if pub_name == "__proto__" {
                    runtime_imports.insert("$yuzuDefine".to_owned());
                    out.push(JsStmt::Expr(JsExpr::Call {
                        callee: Box::new(JsExpr::Ident("$yuzuDefine".to_owned())),
                        args: vec![
                            JsExpr::Ident(mod_name.clone()),
                            JsExpr::String("__proto__".to_owned()),
                            val,
                        ],
                    }));
                } else {
                    out.push(JsStmt::AssignProp {
                        object: mod_name.clone(),
                        property: pub_name,
                        value: val,
                    });
                }
            };

        for sub in &m.items {
            match sub {
                TirItem::Fn(f) if f.visibility == Visibility::Public => {
                    let pub_name = self.interner.resolve(f.name).to_owned();
                    let js_name = self.def_name(f.def_id);
                    emit_prop(pub_name, JsExpr::Ident(js_name), &mut self.runtime_imports);
                }
                TirItem::Const(c) if c.visibility == Visibility::Public => {
                    let pub_name = self.interner.resolve(c.name).to_owned();
                    let js_name = self.def_name(c.def_id);
                    emit_prop(pub_name, JsExpr::Ident(js_name), &mut self.runtime_imports);
                }
                TirItem::Mod(sub_m) if sub_m.visibility == Visibility::Public => {
                    let pub_name = self.interner.resolve(sub_m.name).to_owned();
                    let js_name = self.def_name(sub_m.def_id);
                    emit_prop(pub_name, JsExpr::Ident(js_name), &mut self.runtime_imports);
                }
                TirItem::ExternBlock(eb) => {
                    for ef in &eb.fns {
                        if ef.visibility == Visibility::Public {
                            let pub_name = self.interner.resolve(ef.name).to_owned();
                            let js_name = self.def_name(ef.def_id);
                            emit_prop(pub_name, JsExpr::Ident(js_name), &mut self.runtime_imports);
                        }
                    }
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
            emit_prop(pub_name, val_expr, &mut self.runtime_imports);
        }
    }

    fn emit_return(&mut self, val: Option<JsExpr>, out: &mut Vec<JsStmt>) {
        if self.in_async_fn {
            self.runtime_imports.insert("$yuzuBox".to_owned());
            let boxed = JsExpr::Call {
                callee: Box::new(JsExpr::Ident("$yuzuBox".to_owned())),
                args: vec![val.unwrap_or(JsExpr::Undefined)],
            };
            out.push(JsStmt::Return(Some(boxed)));
        } else {
            out.push(JsStmt::Return(val));
        }
    }

    fn wrap_async_task_body(&mut self, body: Vec<JsStmt>) -> Vec<JsStmt> {
        self.runtime_imports.insert("$yuzuTask".to_owned());
        let iife = JsExpr::Call {
            callee: Box::new(JsExpr::Arrow {
                is_async: true,
                params: Vec::new(),
                body,
            }),
            args: Vec::new(),
        };
        vec![JsStmt::Return(Some(JsExpr::Call {
            callee: Box::new(JsExpr::Ident("$yuzuTask".to_owned())),
            args: vec![iife],
        }))]
    }

    fn emit_await_task(&mut self, task_expr: JsExpr) -> JsExpr {
        self.runtime_imports.insert("$yuzuPromise".to_owned());
        self.runtime_imports.insert("$yuzuUnbox".to_owned());
        JsExpr::Call {
            callee: Box::new(JsExpr::Ident("$yuzuUnbox".to_owned())),
            args: vec![JsExpr::Await(Box::new(JsExpr::Call {
                callee: Box::new(JsExpr::Ident("$yuzuPromise".to_owned())),
                args: vec![task_expr],
            }))],
        }
    }

    fn emit_public_js_async_wrapper(
        &mut self,
        def_id: DefId,
        raw_name: String,
        internal_name: String,
        params: Vec<String>,
        out: &mut Vec<JsStmt>,
    ) {
        let forward_args: Vec<JsExpr> = params.iter().cloned().map(JsExpr::Ident).collect();
        let awaited = self.emit_await_task(JsExpr::Call {
            callee: Box::new(JsExpr::Ident(internal_name)),
            args: forward_args,
        });
        let wrapper_body = vec![JsStmt::Return(Some(awaited))];
        let safe_raw = sanitize_ident(&raw_name);
        if safe_raw == raw_name {
            out.push(JsStmt::FnDecl {
                is_export: true,
                is_async: true,
                name: raw_name,
                params,
                body: wrapper_body,
            });
        } else {
            let local_wrap = format!("$js_exp_{}", def_id.0);
            out.push(JsStmt::FnDecl {
                is_export: false,
                is_async: true,
                name: local_wrap.clone(),
                params,
                body: wrapper_body,
            });
            out.push(JsStmt::ExportAlias {
                local: local_wrap,
                exported: raw_name,
            });
        }
    }

    fn build_js_error_catch_body(&mut self, pass_through: &ExternThrowPassThrough) -> Vec<JsStmt> {
        self.runtime_imports.insert("$yuzuThrow".to_owned());
        let is_yuzu_throw = JsExpr::Binary {
            op: "&&",
            lhs: Box::new(JsExpr::Ident("$e".to_owned())),
            rhs: Box::new(JsExpr::Binary {
                op: "===",
                lhs: Box::new(JsExpr::Member {
                    object: Box::new(JsExpr::Ident("$e".to_owned())),
                    property: "$yuzuThrow".to_owned(),
                }),
                rhs: Box::new(JsExpr::Bool(true)),
            }),
        };
        let pass_through_cond: Option<JsExpr> = match pass_through {
            ExternThrowPassThrough::AnyYuzuThrow => Some(is_yuzu_throw),
            ExternThrowPassThrough::DeclaredTags(tags) => {
                let mut tag_check: Option<JsExpr> = None;
                for &tag in tags {
                    let eq = JsExpr::Binary {
                        op: "===",
                        lhs: Box::new(JsExpr::Member {
                            object: Box::new(JsExpr::Ident("$e".to_owned())),
                            property: "type".to_owned(),
                        }),
                        rhs: Box::new(JsExpr::String(self.interner.resolve(tag).to_owned())),
                    };
                    tag_check = Some(match tag_check {
                        None => eq,
                        Some(prev) => JsExpr::Binary {
                            op: "||",
                            lhs: Box::new(prev),
                            rhs: Box::new(eq),
                        },
                    });
                }
                tag_check.map(|tc| JsExpr::Binary {
                    op: "&&",
                    lhs: Box::new(is_yuzu_throw),
                    rhs: Box::new(tc),
                })
            }
        };
        let throw_js_err = JsStmt::Throw(JsExpr::Call {
            callee: Box::new(JsExpr::Ident("$yuzuThrow".to_owned())),
            args: vec![JsExpr::Object(vec![
                JsObjProp::KeyValue("type".to_owned(), JsExpr::String("JsError".to_owned())),
                JsObjProp::KeyValue("value".to_owned(), JsExpr::Ident("$e".to_owned())),
            ])],
        });
        let mut catch_body = Vec::new();
        if let Some(cond) = pass_through_cond {
            catch_body.push(JsStmt::If {
                cond,
                then_body: vec![JsStmt::Throw(JsExpr::Ident("$e".to_owned()))],
                else_body: None,
            });
        }
        catch_body.push(throw_js_err);
        catch_body
    }

    fn emit_extern_block(&mut self, eb: &TirExternBlock, out: &mut Vec<JsStmt>, is_root: bool) {
        let js_spec = eb.from.strip_prefix("npm:").unwrap_or(&eb.from);
        for ef in &eb.fns {
            let raw_name = self.interner.resolve(ef.name).to_owned();
            let imported = self.ensure_named_import(js_spec, &raw_name);
            let fn_name = self.def_name(ef.def_id);

            let plan = plan_extern_fn(ef, self.tys, self.interner);
            let mut params = Vec::new();
            if ef.abi == EffectAbi::WithCtx {
                params.push("$ctx".to_owned());
            }
            let mut call_args = Vec::with_capacity(ef.params.len());
            for i in 0..ef.params.len() {
                let p = format!("$a{i}");
                params.push(p.clone());
                let arg_expr = if let Some(cb) = plan.param_callbacks.get(i).and_then(|c| *c) {
                    let mut cb_params = Vec::with_capacity(cb.param_count);
                    let mut cb_fwd = Vec::with_capacity(
                        cb.param_count + usize::from(cb.abi == EffectAbi::WithCtx),
                    );
                    if cb.abi == EffectAbi::WithCtx {
                        cb_fwd.push(if ef.abi == EffectAbi::WithCtx {
                            JsExpr::Ident("$ctx".to_owned())
                        } else {
                            JsExpr::Object(Vec::new())
                        });
                    }
                    for j in 0..cb.param_count {
                        let bp = format!("$b{j}");
                        cb_params.push(bp.clone());
                        cb_fwd.push(JsExpr::Ident(bp));
                    }
                    let cb_call = JsExpr::Call {
                        callee: Box::new(JsExpr::Ident(p)),
                        args: cb_fwd,
                    };
                    let cb_ret = if cb.is_async {
                        self.emit_await_task(cb_call)
                    } else {
                        cb_call
                    };
                    JsExpr::Arrow {
                        is_async: cb.is_async,
                        params: cb_params,
                        body: vec![JsStmt::Return(Some(cb_ret))],
                    }
                } else {
                    JsExpr::Ident(p)
                };
                call_args.push(arg_expr);
            }
            let raw_call = JsExpr::Call {
                callee: Box::new(JsExpr::Ident(imported)),
                args: call_args,
            };

            let body = if ef.is_async {
                self.runtime_imports.insert("$yuzuBox".to_owned());
                let boxed_await = JsExpr::Call {
                    callee: Box::new(JsExpr::Ident("$yuzuBox".to_owned())),
                    args: vec![JsExpr::Await(Box::new(raw_call))],
                };
                let inner_body = if plan.wraps_js_error {
                    let catch_body = self.build_js_error_catch_body(&plan.throw_pass_through);
                    vec![JsStmt::TryCatch {
                        try_body: vec![JsStmt::Return(Some(boxed_await))],
                        catch_param: "$e".to_owned(),
                        catch_body,
                    }]
                } else {
                    vec![JsStmt::Return(Some(boxed_await))]
                };
                self.wrap_async_task_body(inner_body)
            } else if plan.returns_task {
                self.runtime_imports.insert("$yuzuTask".to_owned());
                self.runtime_imports.insert("$yuzuBox".to_owned());
                let resolved_p = JsExpr::Call {
                    callee: Box::new(JsExpr::Member {
                        object: Box::new(JsExpr::Ident("Promise".to_owned())),
                        property: "resolve".to_owned(),
                    }),
                    args: vec![raw_call],
                };
                let mut then_args = vec![JsExpr::Ident("$yuzuBox".to_owned())];
                if plan.task_wraps_js_error {
                    let reject_body = self.build_js_error_catch_body(&plan.task_throw_pass_through);
                    then_args.push(JsExpr::Arrow {
                        is_async: false,
                        params: vec!["$e".to_owned()],
                        body: reject_body,
                    });
                }
                let boxed_promise = JsExpr::Call {
                    callee: Box::new(JsExpr::Member {
                        object: Box::new(resolved_p),
                        property: "then".to_owned(),
                    }),
                    args: then_args,
                };
                let task_ret = JsExpr::Call {
                    callee: Box::new(JsExpr::Ident("$yuzuTask".to_owned())),
                    args: vec![boxed_promise],
                };
                if plan.wraps_js_error {
                    let catch_body = self.build_js_error_catch_body(&plan.throw_pass_through);
                    vec![JsStmt::TryCatch {
                        try_body: vec![JsStmt::Return(Some(task_ret))],
                        catch_param: "$e".to_owned(),
                        catch_body,
                    }]
                } else {
                    vec![JsStmt::Return(Some(task_ret))]
                }
            } else if plan.wraps_js_error {
                let catch_body = self.build_js_error_catch_body(&plan.throw_pass_through);
                vec![JsStmt::TryCatch {
                    try_body: vec![JsStmt::Return(Some(raw_call))],
                    catch_param: "$e".to_owned(),
                    catch_body,
                }]
            } else {
                vec![JsStmt::Return(Some(raw_call))]
            };

            if is_root && ef.visibility == Visibility::Public && (ef.is_async || plan.returns_task)
            {
                out.push(JsStmt::FnDecl {
                    is_export: true,
                    is_async: false,
                    name: fn_name.clone(),
                    params: params.clone(),
                    body,
                });
                self.emit_public_js_async_wrapper(ef.def_id, raw_name, fn_name, params, out);
            } else {
                let direct_export =
                    is_root && ef.visibility == Visibility::Public && raw_name == fn_name;
                out.push(JsStmt::FnDecl {
                    is_export: direct_export,
                    is_async: false,
                    name: fn_name.clone(),
                    params,
                    body,
                });
                if is_root && ef.visibility == Visibility::Public && raw_name != fn_name {
                    out.push(JsStmt::ExportAlias {
                        local: fn_name,
                        exported: raw_name,
                    });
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
        let prev_ctx = std::mem::take(&mut self.active_ctx);
        let prev_loops = std::mem::take(&mut self.loop_stack);
        let prev_in_cond = std::mem::replace(&mut self.in_while_cond, 0);
        let prev_in_async = std::mem::replace(&mut self.in_async_fn, f.is_async);
        let mut params =
            Vec::with_capacity(f.params.len() + usize::from(f.abi == EffectAbi::WithCtx));
        if f.abi == EffectAbi::WithCtx {
            params.push("$ctx".to_owned());
            self.active_ctx.push("$ctx".to_owned());
        }
        for &(lid, sym, _) in &f.params {
            params.push(self.hygiene.bind_local(lid, self.interner.resolve(sym)));
        }
        let mut body = Vec::new();
        self.lower_expr_into(&f.body, &EmitTarget::Return, &mut body);
        let final_body = if f.is_async {
            self.wrap_async_task_body(body)
        } else {
            body
        };
        let raw_name = self.interner.resolve(f.name).to_owned();
        let name = self.def_name(f.def_id);
        if is_root && f.visibility == Visibility::Public && f.is_async {
            out.push(JsStmt::FnDecl {
                is_export: true,
                is_async: false,
                name: name.clone(),
                params: params.clone(),
                body: final_body,
            });
            self.emit_public_js_async_wrapper(f.def_id, raw_name, name, params, out);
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
        self.in_async_fn = prev_in_async;
        self.active_ctx = prev_ctx;
        self.loop_stack = prev_loops;
        self.in_while_cond = prev_in_cond;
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
                        EmitTarget::Return => self.emit_return(None, out),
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
                        EmitTarget::Return => self.emit_return(None, out),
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
                let dctx = DecisionLowerCtx {
                    scrut_var: &scrut_var,
                    arms,
                    target,
                    allow_switch,
                    on_fail_rethrow: None,
                };
                self.lower_decision_tree(&tree, &dctx, out);
            }
            TirExprKind::Try {
                body,
                catch_binder,
                arms,
                caught_all,
                ..
            } => {
                let mut try_body = Vec::new();
                self.lower_expr_into(body, target, &mut try_body);

                let err_var = self.hygiene.fresh_temp();
                let mut catch_body = Vec::new();
                // Re-throw non-Yuzu JS exceptions (TypeError, RangeError, etc.) immediately.
                let not_yuzu = JsExpr::Binary {
                    op: "||",
                    lhs: Box::new(JsExpr::Unary {
                        op: "!",
                        expr: Box::new(JsExpr::Ident(err_var.clone())),
                    }),
                    rhs: Box::new(JsExpr::Binary {
                        op: "!==",
                        lhs: Box::new(JsExpr::Member {
                            object: Box::new(JsExpr::Ident(err_var.clone())),
                            property: "$yuzuThrow".to_owned(),
                        }),
                        rhs: Box::new(JsExpr::Bool(true)),
                    }),
                };
                catch_body.push(JsStmt::If {
                    cond: not_yuzu,
                    then_body: vec![JsStmt::Throw(JsExpr::Ident(err_var.clone()))],
                    else_body: None,
                });

                let saved_locals = self.hygiene.snapshot_locals();
                if let Some((lid, sym)) = catch_binder {
                    let binder_name = self.hygiene.bind_local(*lid, self.interner.resolve(*sym));
                    catch_body.push(JsStmt::VarDecl {
                        is_export: false,
                        is_const: true,
                        pat: JsPat::Ident(binder_name),
                        init: Some(JsExpr::Ident(err_var.clone())),
                    });
                }

                if arms.is_empty() {
                    catch_body.push(JsStmt::Throw(JsExpr::Ident(err_var.clone())));
                } else {
                    let tree = build_decision_tree(arms);
                    let allow_switch = !arms.iter().any(|a| {
                        a.guard.as_ref().is_some_and(expr_contains_outer_break)
                            || expr_contains_outer_break(&a.body)
                    });
                    let dctx = DecisionLowerCtx {
                        scrut_var: &err_var,
                        arms,
                        target,
                        allow_switch,
                        on_fail_rethrow: if *caught_all { None } else { Some(&err_var) },
                    };
                    self.lower_decision_tree(&tree, &dctx, &mut catch_body);
                }
                self.hygiene.restore_locals(saved_locals);

                out.push(JsStmt::TryCatch {
                    try_body,
                    catch_param: err_var,
                    catch_body,
                });
            }
            TirExprKind::Provide {
                env,
                body,
                has_outer_ctx,
            } => {
                let env_js = self.lower_expr_to_value(env, out);
                let new_ctx = self.hygiene.fresh_temp();
                let ctx_init = if *has_outer_ctx && let Some(outer) = self.active_ctx.last() {
                    JsExpr::Object(vec![
                        JsObjProp::Spread(JsExpr::Ident(outer.clone())),
                        JsObjProp::Spread(env_js),
                    ])
                } else {
                    env_js
                };
                out.push(JsStmt::VarDecl {
                    is_export: false,
                    is_const: true,
                    pat: JsPat::Ident(new_ctx.clone()),
                    init: Some(ctx_init),
                });
                self.active_ctx.push(new_ctx);
                self.lower_expr_into(body, target, out);
                self.active_ctx.pop();
            }
            TirExprKind::Throw(inner) => {
                let thrown = self.lower_throw_payload(inner, out);
                out.push(JsStmt::Throw(thrown));
            }
            _ => {
                let val = self.lower_expr_to_value(expr, out);
                match target {
                    EmitTarget::Return => self.emit_return(Some(val), out),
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

    fn lower_throw_payload(&mut self, inner: &TirExpr, out: &mut Vec<JsStmt>) -> JsExpr {
        self.runtime_imports.insert("$yuzuThrow".to_owned());
        let val = self.lower_expr_to_value(inner, out);
        JsExpr::Call {
            callee: Box::new(JsExpr::Ident("$yuzuThrow".to_owned())),
            args: vec![val],
        }
    }

    fn build_simple_abi_wrapper(
        inner: JsExpr,
        outer_abi: EffectAbi,
        inner_abi: EffectAbi,
        param_count: usize,
        prefix: &str,
    ) -> JsExpr {
        let mut params =
            Vec::with_capacity(param_count + usize::from(outer_abi == EffectAbi::WithCtx));
        if outer_abi == EffectAbi::WithCtx {
            params.push("$ctx".to_owned());
        }
        let mut args =
            Vec::with_capacity(param_count + usize::from(inner_abi == EffectAbi::WithCtx));
        if inner_abi == EffectAbi::WithCtx {
            args.push(if outer_abi == EffectAbi::WithCtx {
                JsExpr::Ident("$ctx".to_owned())
            } else {
                JsExpr::Object(Vec::new())
            });
        }
        for i in 0..param_count {
            let p = format!("{prefix}{i}");
            params.push(p.clone());
            args.push(JsExpr::Ident(p));
        }
        JsExpr::Arrow {
            is_async: false,
            params,
            body: vec![JsStmt::Return(Some(JsExpr::Call {
                callee: Box::new(inner),
                args,
            }))],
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
            Literal::Float(f) => {
                if f.is_nan() {
                    JsExpr::Ident("NaN".to_owned())
                } else if *f == f64::INFINITY {
                    JsExpr::Ident("Infinity".to_owned())
                } else if *f == f64::NEG_INFINITY {
                    JsExpr::Unary {
                        op: "-",
                        expr: Box::new(JsExpr::Ident("Infinity".to_owned())),
                    }
                } else if *f == 0.0 && f.is_sign_negative() {
                    JsExpr::Number("-0".to_owned())
                } else {
                    JsExpr::Number(f.to_string())
                }
            }
            Literal::BigInt(raw) => JsExpr::BigInt(raw.clone()),
            Literal::String(s) => JsExpr::String(s.clone()),
        }
    }

    fn lower_decision_tree(
        &mut self,
        tree: &DecisionTree,
        ctx: &DecisionLowerCtx<'_>,
        out: &mut Vec<JsStmt>,
    ) {
        match tree {
            DecisionTree::Fail => {
                if let Some(err_var) = ctx.on_fail_rethrow {
                    out.push(JsStmt::Throw(JsExpr::Ident(err_var.to_owned())));
                }
            }
            DecisionTree::Leaf {
                arm_index,
                bindings,
                has_guard,
                fallback,
            } => {
                let arm = &ctx.arms[*arm_index];
                let saved_locals = self.hygiene.snapshot_locals();
                let mut leaf_stmts = Vec::new();
                for (lid, sym, path) in bindings {
                    let rhs = self.lower_access_path(ctx.scrut_var, path);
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
                    self.lower_expr_into(&arm.body, ctx.target, &mut then_body);
                    self.hygiene.restore_locals(saved_locals);

                    let else_body = if let Some(fb) = fallback.as_deref() {
                        let mut fb_stmts = Vec::new();
                        self.lower_decision_tree(fb, ctx, &mut fb_stmts);
                        Some(fb_stmts)
                    } else {
                        ctx.on_fail_rethrow
                            .map(|ev| vec![JsStmt::Throw(JsExpr::Ident(ev.to_owned()))])
                    };
                    leaf_stmts.push(JsStmt::If {
                        cond,
                        then_body,
                        else_body,
                    });
                    out.extend(leaf_stmts);
                } else {
                    self.lower_expr_into(&arm.body, ctx.target, &mut leaf_stmts);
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
                    object: Box::new(self.lower_access_path(ctx.scrut_var, path)),
                    property: "type".to_owned(),
                };
                if ctx.allow_switch && cases.len() >= 3 {
                    let mut js_cases = Vec::with_capacity(
                        cases.len()
                            + usize::from(default.is_some() || ctx.on_fail_rethrow.is_some()),
                    );
                    for (tag, subtree) in cases {
                        let mut body = Vec::new();
                        self.lower_decision_tree(subtree, ctx, &mut body);
                        if !matches!(body.last(), Some(JsStmt::Return(_) | JsStmt::Throw(_))) {
                            body.push(JsStmt::Break(None));
                        }
                        js_cases.push((
                            Some(JsExpr::String(self.interner.resolve(*tag).to_owned())),
                            body,
                        ));
                    }
                    if let Some(def_tree) = default {
                        let mut body = Vec::new();
                        self.lower_decision_tree(def_tree, ctx, &mut body);
                        if !matches!(body.last(), Some(JsStmt::Return(_) | JsStmt::Throw(_))) {
                            body.push(JsStmt::Break(None));
                        }
                        js_cases.push((None, body));
                    } else if let Some(err_var) = ctx.on_fail_rethrow {
                        js_cases
                            .push((None, vec![JsStmt::Throw(JsExpr::Ident(err_var.to_owned()))]));
                    }
                    out.push(JsStmt::Switch {
                        discr,
                        cases: js_cases,
                    });
                } else {
                    let mut current_else: Option<Vec<JsStmt>> =
                        if let Some(def_tree) = default.as_deref() {
                            let mut body = Vec::new();
                            self.lower_decision_tree(def_tree, ctx, &mut body);
                            Some(body)
                        } else {
                            ctx.on_fail_rethrow
                                .map(|ev| vec![JsStmt::Throw(JsExpr::Ident(ev.to_owned()))])
                        };
                    for (tag, subtree) in cases.iter().rev() {
                        let cond = JsExpr::Binary {
                            op: "===",
                            lhs: Box::new(discr.clone()),
                            rhs: Box::new(JsExpr::String(self.interner.resolve(*tag).to_owned())),
                        };
                        let mut then_body = Vec::new();
                        self.lower_decision_tree(subtree, ctx, &mut then_body);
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
                let target_expr = self.lower_access_path(ctx.scrut_var, path);
                let mut current_else: Option<Vec<JsStmt>> =
                    if let Some(def_tree) = default.as_deref() {
                        let mut body = Vec::new();
                        self.lower_decision_tree(def_tree, ctx, &mut body);
                        Some(body)
                    } else {
                        ctx.on_fail_rethrow
                            .map(|ev| vec![JsStmt::Throw(JsExpr::Ident(ev.to_owned()))])
                    };
                for (lit, subtree) in cases.iter().rev() {
                    let cond = JsExpr::Binary {
                        op: "===",
                        lhs: Box::new(target_expr.clone()),
                        rhs: Box::new(self.lower_literal(lit)),
                    };
                    let mut then_body = Vec::new();
                    self.lower_decision_tree(subtree, ctx, &mut then_body);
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
                match builtin.runtime_file() {
                    StdRuntimeFile::Runtime => {
                        self.runtime_imports.insert(sym.clone());
                    }
                    StdRuntimeFile::Core => {
                        self.core_imports.insert(sym.clone());
                    }
                    StdRuntimeFile::Async => {
                        self.async_imports.insert(sym.clone());
                    }
                    StdRuntimeFile::Json => {
                        self.json_imports.insert(sym.clone());
                    }
                }
                JsExpr::Ident(sym)
            }
            TirExprKind::PerformAsk => self
                .active_ctx
                .last()
                .map_or_else(|| JsExpr::Object(Vec::new()), |c| JsExpr::Ident(c.clone())),
            TirExprKind::Await(inner) => {
                let inner_js = self.lower_expr_to_value(inner, stmts);
                self.emit_await_task(inner_js)
            }
            TirExprKind::EffectAdapt {
                inner,
                is_async,
                outer_abi,
                inner_abi,
                param_adapts,
                ret_adapt,
            } => {
                let inner_js = self.lower_expr_to_value(inner, stmts);
                // Only skip eager hoisting for immutable top-level `DefRef`/`StdBuiltin` idents.
                // Everything else (`Local` which may be `let mut`, `Field`/`Member`, `Await`,
                // `Call`, `Closure`, etc.) MUST be eagerly bound into `const $tmp` so it is
                // evaluated once in the outer scope (never deferred into the wrapper arrow).
                let is_immutable_ident = matches!(
                    inner.kind,
                    TirExprKind::DefRef(_) | TirExprKind::StdBuiltin(_)
                ) && matches!(inner_js, JsExpr::Ident(_));
                let callee = if is_immutable_ident {
                    inner_js
                } else {
                    let tmp = self.hygiene.fresh_temp();
                    stmts.push(JsStmt::VarDecl {
                        is_export: false,
                        is_const: true,
                        pat: JsPat::Ident(tmp.clone()),
                        init: Some(inner_js),
                    });
                    JsExpr::Ident(tmp)
                };
                let mut params = Vec::with_capacity(
                    param_adapts.len() + usize::from(*outer_abi == EffectAbi::WithCtx),
                );
                if *outer_abi == EffectAbi::WithCtx {
                    params.push("$ctx".to_owned());
                }
                let mut forward_args = Vec::with_capacity(
                    param_adapts.len() + usize::from(*inner_abi == EffectAbi::WithCtx),
                );
                if *inner_abi == EffectAbi::WithCtx {
                    forward_args.push(if *outer_abi == EffectAbi::WithCtx {
                        JsExpr::Ident("$ctx".to_owned())
                    } else {
                        JsExpr::Object(Vec::new())
                    });
                }
                for (i, pa) in param_adapts.iter().enumerate() {
                    let p = format!("$a{i}");
                    params.push(p.clone());
                    let arg_expr = match pa {
                        FnParamAdapt::Pass => JsExpr::Ident(p),
                        FnParamAdapt::AdaptFn {
                            outer_abi: caller_passes,
                            inner_abi: callee_expects,
                            param_count,
                        } => Self::build_simple_abi_wrapper(
                            JsExpr::Ident(p),
                            *callee_expects,
                            *caller_passes,
                            *param_count,
                            "$b",
                        ),
                    };
                    forward_args.push(arg_expr);
                }
                let call = JsExpr::Call {
                    callee: Box::new(callee),
                    args: forward_args,
                };
                let body = if let Some(FnReturnAdapt {
                    outer_abi: ret_out,
                    inner_abi: ret_in,
                    param_count,
                }) = ret_adapt.as_deref()
                {
                    let res_tmp = self.hygiene.fresh_temp();
                    let wrapped = Self::build_simple_abi_wrapper(
                        JsExpr::Ident(res_tmp.clone()),
                        *ret_out,
                        *ret_in,
                        *param_count,
                        "$r",
                    );
                    if *is_async {
                        self.runtime_imports.insert("$yuzuBox".to_owned());
                        let awaited = self.emit_await_task(call);
                        let inner_body = vec![
                            JsStmt::VarDecl {
                                is_export: false,
                                is_const: true,
                                pat: JsPat::Ident(res_tmp),
                                init: Some(awaited),
                            },
                            JsStmt::Return(Some(JsExpr::Call {
                                callee: Box::new(JsExpr::Ident("$yuzuBox".to_owned())),
                                args: vec![wrapped],
                            })),
                        ];
                        self.wrap_async_task_body(inner_body)
                    } else {
                        vec![
                            JsStmt::VarDecl {
                                is_export: false,
                                is_const: true,
                                pat: JsPat::Ident(res_tmp),
                                init: Some(call),
                            },
                            JsStmt::Return(Some(wrapped)),
                        ]
                    }
                } else {
                    vec![JsStmt::Return(Some(call))]
                };
                JsExpr::Arrow {
                    is_async: false,
                    params,
                    body,
                }
            }
            TirExprKind::Throw(inner) => {
                let thrown = self.lower_throw_payload(inner, stmts);
                stmts.push(JsStmt::Throw(thrown));
                JsExpr::Undefined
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
                let refs: Vec<&TirExpr> = elems.iter().collect();
                let vals = self.lower_exprs_left_to_right(&refs, stmts);
                let items = vals.into_iter().map(JsArrayElem::Expr).collect();
                JsExpr::Array(items)
            }
            TirExprKind::Record { spread, fields } => {
                let mut refs: Vec<&TirExpr> =
                    Vec::with_capacity(fields.len() + usize::from(spread.is_some()));
                if let Some(sp) = spread {
                    refs.push(sp);
                }
                for (_, val) in fields {
                    refs.push(val);
                }
                let mut vals = self.lower_exprs_left_to_right(&refs, stmts).into_iter();
                let mut props = Vec::with_capacity(refs.len());
                if spread.is_some()
                    && let Some(sp_js) = vals.next()
                {
                    props.push(JsObjProp::Spread(sp_js));
                }
                for ((name, _), v) in fields.iter().zip(vals) {
                    let key = self.interner.resolve(*name).to_owned();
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
                let mut lr = self
                    .lower_exprs_left_to_right(&[lhs.as_ref(), rhs.as_ref()], stmts)
                    .into_iter();
                let l = lr.next().unwrap_or(JsExpr::Undefined);
                let r = lr.next().unwrap_or(JsExpr::Undefined);
                match op {
                    ResolvedBinOp::IntDiv => {
                        self.runtime_imports.insert("$yuzuIntDiv".to_owned());
                        JsExpr::Call {
                            callee: Box::new(JsExpr::Ident("$yuzuIntDiv".to_owned())),
                            args: vec![l, r],
                        }
                    }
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
                            ResolvedBinOp::IntDiv
                            | ResolvedBinOp::ArrayConcat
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
            TirExprKind::Call {
                callee,
                callee_abi,
                is_async_call,
                immediate_await,
                args,
            } => {
                let mut refs: Vec<&TirExpr> = Vec::with_capacity(1 + args.len());
                refs.push(callee);
                for a in args {
                    refs.push(a);
                }
                let mut vals = self.lower_exprs_left_to_right(&refs, stmts).into_iter();
                let c = vals.next().unwrap_or(JsExpr::Undefined);
                let mut js_args =
                    Vec::with_capacity(args.len() + usize::from(*callee_abi == EffectAbi::WithCtx));
                if *callee_abi == EffectAbi::WithCtx {
                    js_args.push(self.active_ctx.last().map_or_else(
                        || JsExpr::Object(Vec::new()),
                        |ctx_var| JsExpr::Ident(ctx_var.clone()),
                    ));
                }
                js_args.extend(vals);
                let call = JsExpr::Call {
                    callee: Box::new(c),
                    args: js_args,
                };
                if *is_async_call && !*immediate_await {
                    self.runtime_imports.insert("$yuzuSpawn".to_owned());
                    JsExpr::Call {
                        callee: Box::new(JsExpr::Ident("$yuzuSpawn".to_owned())),
                        args: vec![call],
                    }
                } else {
                    call
                }
            }
            TirExprKind::Closure {
                is_async,
                abi,
                params,
                body,
            } => {
                let prev_ctx = std::mem::take(&mut self.active_ctx);
                let prev_loops = std::mem::take(&mut self.loop_stack);
                let prev_in_cond = std::mem::replace(&mut self.in_while_cond, 0);
                let prev_in_async = std::mem::replace(&mut self.in_async_fn, *is_async);
                let mut js_params =
                    Vec::with_capacity(params.len() + usize::from(*abi == EffectAbi::WithCtx));
                if *abi == EffectAbi::WithCtx {
                    js_params.push("$ctx".to_owned());
                    self.active_ctx.push("$ctx".to_owned());
                }
                for &(lid, sym, _) in params {
                    js_params.push(self.hygiene.bind_local(lid, self.interner.resolve(sym)));
                }
                let mut js_body = Vec::new();
                self.lower_expr_into(body, &EmitTarget::Return, &mut js_body);
                let final_body = if *is_async {
                    self.wrap_async_task_body(js_body)
                } else {
                    js_body
                };
                self.in_async_fn = prev_in_async;
                self.active_ctx = prev_ctx;
                self.loop_stack = prev_loops;
                self.in_while_cond = prev_in_cond;
                JsExpr::Arrow {
                    is_async: false,
                    params: js_params,
                    body: final_body,
                }
            }
            TirExprKind::Block {
                stmts: block_stmts,
                tail: Some(t),
            } if block_stmts.is_empty() => self.lower_expr_to_value(t, stmts),
            TirExprKind::Block { .. }
            | TirExprKind::If { .. }
            | TirExprKind::Match { .. }
            | TirExprKind::Try { .. }
            | TirExprKind::Provide { .. } => {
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
                            | TirExprKind::Try { .. }
                            | TirExprKind::Provide { .. }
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
                let label = format!("$L{}", self.loop_label_counter);
                self.loop_label_counter += 1;
                self.loop_stack.push(LoopTarget { label, used: false });
                let prev_in_cond = std::mem::replace(&mut self.in_while_cond, 0);
                let mut body_stmts = Vec::new();
                self.lower_expr_into(body, &EmitTarget::Discard, &mut body_stmts);
                self.in_while_cond = prev_in_cond;
                let target_label = self
                    .loop_stack
                    .pop()
                    .and_then(|t| t.used.then_some(t.label));
                out.push(JsStmt::ForOf {
                    label: target_label,
                    pat: pat_js,
                    iter: iter_js,
                    body: body_stmts,
                });
            }
            TirStmt::While { cond, body } => {
                let mut cond_prelude = Vec::new();
                self.in_while_cond += 1;
                let cond_js = self.lower_expr_to_value(cond, &mut cond_prelude);
                self.in_while_cond -= 1;

                let label = format!("$L{}", self.loop_label_counter);
                self.loop_label_counter += 1;
                self.loop_stack.push(LoopTarget { label, used: false });
                let prev_in_cond = std::mem::replace(&mut self.in_while_cond, 0);
                let mut body_stmts = Vec::new();
                self.lower_expr_into(body, &EmitTarget::Discard, &mut body_stmts);
                self.in_while_cond = prev_in_cond;
                let target_label = self
                    .loop_stack
                    .pop()
                    .and_then(|t| t.used.then_some(t.label));

                if cond_prelude.is_empty() {
                    out.push(JsStmt::While {
                        label: target_label,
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
                        then_body: vec![JsStmt::Break(None)],
                        else_body: None,
                    });
                    loop_body.extend(body_stmts);
                    out.push(JsStmt::While {
                        label: target_label,
                        cond: JsExpr::Bool(true),
                        body: loop_body,
                    });
                }
            }
            TirStmt::Return(expr) => {
                if let Some(e) = expr {
                    self.lower_expr_into(e, &EmitTarget::Return, out);
                } else {
                    self.emit_return(None, out);
                }
            }
            TirStmt::Throw(expr) => {
                let thrown = self.lower_throw_payload(expr, out);
                out.push(JsStmt::Throw(thrown));
            }
            TirStmt::Break => {
                let label = if self.in_while_cond > 0
                    && let Some(outer) = self.loop_stack.last_mut()
                {
                    outer.used = true;
                    Some(outer.label.clone())
                } else {
                    None
                };
                out.push(JsStmt::Break(label));
            }
            TirStmt::Continue => {
                let label = if self.in_while_cond > 0
                    && let Some(outer) = self.loop_stack.last_mut()
                {
                    outer.used = true;
                    Some(outer.label.clone())
                } else {
                    None
                };
                out.push(JsStmt::Continue(label));
            }
            TirStmt::Expr(e) => self.lower_expr_into(e, &EmitTarget::Discard, out),
        }
    }

    fn is_eval_order_pure(tir: &TirExpr, js: &JsExpr) -> bool {
        matches!(
            (&tir.kind, js),
            (TirExprKind::Literal(_), _)
                | (
                    TirExprKind::DefRef(_) | TirExprKind::StdBuiltin(_),
                    JsExpr::Ident(_)
                )
                | (
                    _,
                    JsExpr::Undefined
                        | JsExpr::Bool(_)
                        | JsExpr::Number(_)
                        | JsExpr::BigInt(_)
                        | JsExpr::String(_)
                )
        )
    }

    /// Evaluates `exprs` in strict left-to-right order: whenever a later operand emits prelude
    /// statements, every earlier non-pure operand is spilled into a `const $tmp` before those
    /// prelude statements execute.
    fn lower_exprs_left_to_right(
        &mut self,
        exprs: &[&TirExpr],
        stmts: &mut Vec<JsStmt>,
    ) -> Vec<JsExpr> {
        if exprs.is_empty() {
            return Vec::new();
        }
        let mut lowered: Vec<(Vec<JsStmt>, JsExpr)> = Vec::with_capacity(exprs.len());
        for &e in exprs {
            let mut prelude = Vec::new();
            let val = self.lower_expr_to_value(e, &mut prelude);
            lowered.push((prelude, val));
        }
        let last_with_prelude = lowered.iter().rposition(|(p, _)| !p.is_empty());
        let mut results = Vec::with_capacity(exprs.len());
        for (idx, (prelude, val)) in lowered.into_iter().enumerate() {
            stmts.extend(prelude);
            let needs_spill = last_with_prelude.is_some_and(|last| idx < last)
                && !Self::is_eval_order_pure(exprs[idx], &val);
            if needs_spill {
                let tmp = self.hygiene.fresh_temp();
                stmts.push(JsStmt::VarDecl {
                    is_export: false,
                    is_const: true,
                    pat: JsPat::Ident(tmp.clone()),
                    init: Some(val),
                });
                results.push(JsExpr::Ident(tmp));
            } else {
                results.push(val);
            }
        }
        results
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
        TirExprKind::Unary { expr: inner, .. }
        | TirExprKind::Throw(inner)
        | TirExprKind::Await(inner)
        | TirExprKind::EffectAdapt { inner, .. } => expr_contains_outer_break(inner),
        TirExprKind::Binary { lhs, rhs, .. } => {
            expr_contains_outer_break(lhs) || expr_contains_outer_break(rhs)
        }
        TirExprKind::Field { base, .. } => expr_contains_outer_break(base),
        TirExprKind::Call { callee, args, .. } => {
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
        TirExprKind::Try { body, arms, .. } => {
            expr_contains_outer_break(body)
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(expr_contains_outer_break)
                        || expr_contains_outer_break(&a.body)
                })
        }
        TirExprKind::Provide { env, body, .. } => {
            expr_contains_outer_break(env) || expr_contains_outer_break(body)
        }
        TirExprKind::Closure { .. }
        | TirExprKind::Literal(_)
        | TirExprKind::Local(_)
        | TirExprKind::DefRef(_)
        | TirExprKind::StdBuiltin(_)
        | TirExprKind::PerformAsk
        | TirExprKind::Error => false,
    }
}

fn stmt_contains_outer_break(stmt: &TirStmt) -> bool {
    match stmt {
        TirStmt::Break => true,
        TirStmt::For { iter, .. } => expr_contains_outer_break(iter),
        TirStmt::While { cond, .. } => expr_contains_outer_break(cond),
        TirStmt::Let { value, .. }
        | TirStmt::Assign { value, .. }
        | TirStmt::Expr(value)
        | TirStmt::Throw(value) => expr_contains_outer_break(value),
        TirStmt::Return(e) => e.as_ref().is_some_and(expr_contains_outer_break),
        TirStmt::Continue => false,
    }
}
