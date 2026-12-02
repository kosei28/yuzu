//! Destination-Driven TIR-to-JS-AST lowering with pattern decision trees and multi-file ESM.

mod async_abi;
mod expr;
mod extern_abi;
mod item;
mod pattern;
mod stmt;

use yuzu_base::{FileId, FxIndexMap, FxIndexSet, Interner, fx_index_map, fx_index_set};
use yuzu_hir::Visibility;
use yuzu_std::StdRuntimeFile;
use yuzu_ty::{DefId, ScopeOwner, TirItem, TirMod, TirModule, TyInterner};

use crate::ast::{JsExpr, JsModule};
use crate::hygiene::HygieneScope;
use crate::imports::ImportTable;
use crate::link::collect_async_task_defs;
use crate::naming::{ModuleNames, STD_OUT_DIR_NAME};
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
    /// Cross-file async / Task-returning definitions mapped to their JS parameter arity.
    pub external_async_defs: FxIndexMap<DefId, usize>,
    /// Private definitions in the current module that must additionally be exported under
    /// internal `$yuzu_priv_<id>` aliases for cross-file specialized functions.
    pub extra_private_exports: Vec<(DefId, String)>,
}

impl Default for EmitContext {
    fn default() -> Self {
        Self {
            std_import_prefix: format!("./{STD_OUT_DIR_NAME}/"),
            external_defs: fx_index_map(),
            file_import_paths: fx_index_map(),
            external_async_defs: fx_index_map(),
            extra_private_exports: Vec::new(),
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
    pub needed_runtime_files: FxIndexSet<StdRuntimeFile>,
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
    let names = ModuleNames::collect(module.file, &module.items, &module.reexports, tys, interner);
    let mut async_task_defs = ctx.external_async_defs.clone();
    collect_async_task_defs(&module.items, tys, &mut async_task_defs);

    let mut local_defs = fx_index_set();
    collect_local_defs(&module.items, &mut local_defs);
    let public_mods = collect_public_mods(module);

    let mut lowerer = ModuleLowerer {
        tys,
        interner,
        ctx,
        module,
        names,
        imports: ImportTable::new(),
        async_task_defs,
        local_defs,
        public_mods,
        exported_async_internals: fx_index_set(),
    };

    let mut stmts = Vec::new();
    let mut module_hygiene = lowerer.new_hygiene();
    // 4-phase module emission:
    // 1. All hoisted `function` declarations & `extern` wrappers (ready for any `const` init).
    // 2. All `const` declarations topologically sorted by eager initializer dependencies (no TDZ).
    // 3. Inline `mod` namespace objects bottom-up (referencing already-initialized fns & consts),
    //    root re-exports, and internal private exports.
    // 4. File-root executable statements in source order (sharing module hygiene with `const`s).
    lowerer.emit_fns_and_externs(&module.items, &mut stmts, true);
    lowerer.emit_consts_topologically(&module.items, &mut module_hygiene, &mut stmts);
    lowerer.emit_mod_objects(&module.items, &mut stmts, true);
    lowerer.emit_root_reexports(&mut stmts);
    lowerer.emit_extra_private_exports(&mut stmts);
    lowerer.emit_top_level_stmts(&module.top_level_stmts, &mut module_hygiene, &mut stmts);

    let needed_runtime_files = lowerer.imports.needed_runtime_files();
    let needs_runtime = needed_runtime_files.contains(&StdRuntimeFile::Runtime);
    let needs_core = needed_runtime_files.contains(&StdRuntimeFile::Core);
    let needs_async = needed_runtime_files.contains(&StdRuntimeFile::Async);
    let needs_json = needed_runtime_files.contains(&StdRuntimeFile::Json);
    let imports = lowerer.imports.into_js_imports(&ctx.std_import_prefix);
    let code = print_module(&JsModule { imports, stmts });

    EmitOutput {
        code,
        needs_runtime,
        needs_core,
        needs_async,
        needs_json,
        needed_runtime_files,
    }
}

fn collect_local_defs(items: &[TirItem], out: &mut FxIndexSet<DefId>) {
    for item in items {
        match item {
            TirItem::Mod(m) => {
                out.insert(m.def_id);
                collect_local_defs(&m.items, out);
            }
            TirItem::Fn(f) => {
                out.insert(f.def_id);
            }
            TirItem::Const(c) => {
                out.insert(c.def_id);
            }
            TirItem::ExternBlock(eb) => {
                for ef in &eb.fns {
                    out.insert(ef.def_id);
                }
            }
        }
    }
}

fn index_local_mods<'a>(items: &'a [TirItem], out: &mut FxIndexMap<DefId, &'a TirMod>) {
    for item in items {
        if let TirItem::Mod(m) = item {
            out.insert(m.def_id, m);
            index_local_mods(&m.items, out);
        }
    }
}

fn collect_public_mods(module: &TirModule) -> FxIndexSet<DefId> {
    let mut local_mods = fx_index_map();
    index_local_mods(&module.items, &mut local_mods);

    let mut worklist: Vec<DefId> = Vec::new();
    for item in &module.items {
        if let TirItem::Mod(m) = item
            && m.visibility == Visibility::Public
        {
            worklist.push(m.def_id);
        }
    }
    for reexp in &module.reexports {
        if reexp.owner == ScopeOwner::File(module.file)
            && !reexp.is_namespace
            && local_mods.contains_key(&reexp.target)
        {
            worklist.push(reexp.target);
        }
    }

    let mut public_mods = fx_index_set();
    while let Some(mod_def) = worklist.pop() {
        if !public_mods.insert(mod_def) {
            continue;
        }
        let Some(m) = local_mods.get(&mod_def) else {
            continue;
        };
        for sub in &m.items {
            if let TirItem::Mod(sub_m) = sub
                && sub_m.visibility == Visibility::Public
            {
                worklist.push(sub_m.def_id);
            }
        }
        for reexp in &module.reexports {
            if reexp.owner == ScopeOwner::InlineMod(mod_def)
                && !reexp.is_namespace
                && local_mods.contains_key(&reexp.target)
            {
                worklist.push(reexp.target);
            }
        }
    }
    public_mods
}

/// Module-level lowering state shared across all items in one [`TirModule`].
pub(super) struct ModuleLowerer<'a> {
    pub(super) tys: &'a mut TyInterner,
    pub(super) interner: &'a Interner,
    pub(super) ctx: &'a EmitContext,
    pub(super) module: &'a TirModule,
    pub(super) names: ModuleNames,
    pub(super) imports: ImportTable,
    pub(super) async_task_defs: FxIndexMap<DefId, usize>,
    pub(super) local_defs: FxIndexSet<DefId>,
    pub(super) public_mods: FxIndexSet<DefId>,
    pub(super) exported_async_internals: FxIndexSet<DefId>,
}

impl ModuleLowerer<'_> {
    pub(super) fn new_hygiene(&self) -> HygieneScope {
        HygieneScope::with_reserved(self.names.reserved_names())
    }

    pub(super) fn def_name(&self, id: DefId) -> String {
        self.names.def_name(id)
    }

    pub(super) fn lower_def_ref_expr(&mut self, did: DefId) -> JsExpr {
        if let Some(ext) = self.ctx.external_defs.get(&did).cloned() {
            let local_root = self
                .imports
                .ensure_named_import(&ext.import_from, &ext.root_export);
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
}

#[derive(Clone, Debug)]
pub(super) struct LoopTarget {
    pub(super) label: String,
    pub(super) used: bool,
}

/// Isolated per-function / per-const / per-closure / top-level lowering state so nested bodies
/// never require manual save/restore of `active_ctx`, `loop_stack`, `in_while_cond`, or `in_async_fn`.
pub(super) struct FnLowerer<'m, 'h, 'a> {
    pub(super) m: &'m mut ModuleLowerer<'a>,
    pub(super) hygiene: &'h mut HygieneScope,
    pub(super) active_ctx: Vec<String>,
    pub(super) loop_stack: Vec<LoopTarget>,
    pub(super) loop_label_counter: u32,
    /// Non-zero while lowering a `while` condition (which may be emitted inside a synthetic
    /// `while (true)` and therefore needs labeled jumps to reach enclosing loops).
    pub(super) in_while_cond: u32,
    /// `true` while lowering the body of an `async fn` or `async` closure so `return` statements
    /// box values with `$yuzuBox(...)` to prevent ECMAScript Promise/Thenable assimilation.
    pub(super) in_async_fn: bool,
}

impl<'m, 'h, 'a> FnLowerer<'m, 'h, 'a> {
    pub(super) fn new(
        m: &'m mut ModuleLowerer<'a>,
        hygiene: &'h mut HygieneScope,
        in_async_fn: bool,
    ) -> Self {
        Self {
            m,
            hygiene,
            active_ctx: Vec::new(),
            loop_stack: Vec::new(),
            loop_label_counter: 0,
            in_while_cond: 0,
            in_async_fn,
        }
    }
}

#[cfg(test)]
mod tests {
    use yuzu_base::{FileId, Interner, Span, TextRange};
    use yuzu_hir::{Literal, Visibility};
    use yuzu_std::StdBuiltinFn;
    use yuzu_ty::{
        EffectAbi, EffectRow, LocalId, ScopeOwner, TirExpr, TirExprKind, TirExternBlock,
        TirExternFn, TirFn, TirItem, TirMod, TirModule, TirReexport, TyInterner, TyKind,
    };

    use super::*;

    #[test]
    fn async_all_only_module_marks_needs_runtime_true() {
        let mut interner = Interner::new();
        let mut tys = TyInterner::new();
        let span = Span::new(FileId::new(0), TextRange::empty(0.into()));
        let run_sym = interner.intern("run");
        let tasks_sym = interner.intern("tasks");

        let arr_ty = tys.alloc(TyKind::Array(tys.int));
        let body = TirExpr {
            ty: arr_ty,
            span,
            kind: TirExprKind::Call {
                callee: Box::new(TirExpr {
                    ty: tys.error,
                    span,
                    kind: TirExprKind::StdBuiltin(StdBuiltinFn::AsyncAll),
                }),
                callee_abi: EffectAbi::Pure,
                is_async_call: false,
                immediate_await: false,
                args: vec![TirExpr {
                    ty: arr_ty,
                    span,
                    kind: TirExprKind::Local(LocalId(0)),
                }],
            },
        };
        let module = TirModule {
            file: FileId::new(0),
            items: vec![TirItem::Fn(TirFn {
                def_id: DefId(0),
                name: run_sym,
                visibility: Visibility::Public,
                is_async: false,
                abi: EffectAbi::Pure,
                params: vec![(LocalId(0), tasks_sym, arr_ty)],
                ret_ty: arr_ty,
                body,
                transparent_scopes: Vec::new(),
            })],
            top_level_stmts: Vec::new(),
            comptime_fns: Vec::new(),
            reexports: Vec::new(),
            local_tys: fx_index_map(),
        };

        let out = emit_module(&module, &mut tys, &interner);
        assert!(out.needs_async);
        assert!(
            out.needs_runtime,
            "async.mjs imports runtime.mjs so needs_runtime must be true"
        );
        assert!(out.needed_runtime_files.contains(&StdRuntimeFile::Runtime));
        assert!(out.needed_runtime_files.contains(&StdRuntimeFile::Async));
    }

    #[test]
    fn sync_extern_returning_task_uses_yuzu_from_promise_instead_of_global_promise() {
        let mut interner = Interner::new();
        let mut tys = TyInterner::new();
        let fetch_sym = interner.intern("fetchOne");
        let task_ty = tys.alloc(TyKind::Task {
            ok: tys.int,
            err: tys.never,
        });
        let module = TirModule {
            file: FileId::new(0),
            items: vec![TirItem::ExternBlock(TirExternBlock {
                from: "./host.mjs".to_owned(),
                fns: vec![TirExternFn {
                    def_id: DefId(0),
                    name: fetch_sym,
                    visibility: Visibility::Public,
                    is_async: false,
                    abi: EffectAbi::Pure,
                    params: Vec::new(),
                    ret_ty: task_ty,
                    effects: EffectRow::pure(),
                    transparent_scopes: Vec::new(),
                }],
            })],
            top_level_stmts: Vec::new(),
            comptime_fns: Vec::new(),
            reexports: Vec::new(),
            local_tys: fx_index_map(),
        };

        let out = emit_module(&module, &mut tys, &interner);
        assert!(out.code.contains("$yuzuFromPromise"), "{}", out.code);
        assert!(
            !out.code.contains("Promise.resolve"),
            "must not emit bare Promise.resolve that can be shadowed:\n{}",
            out.code
        );
    }

    #[test]
    fn root_reexport_of_nested_async_fn_emits_js_promise_wrapper_and_internal_export() {
        let mut interner = Interner::new();
        let mut tys = TyInterner::new();
        let span = Span::new(FileId::new(0), TextRange::empty(0.into()));
        let inner_sym = interner.intern("Inner");
        let work_sym = interner.intern("work");
        let alias_sym = interner.intern("publicWork");

        let module = TirModule {
            file: FileId::new(0),
            items: vec![TirItem::Mod(TirMod {
                def_id: DefId(0),
                name: inner_sym,
                visibility: Visibility::Private,
                items: vec![TirItem::Fn(TirFn {
                    def_id: DefId(1),
                    name: work_sym,
                    visibility: Visibility::Public,
                    is_async: true,
                    abi: EffectAbi::Pure,
                    params: Vec::new(),
                    ret_ty: tys.int,
                    body: TirExpr {
                        ty: tys.int,
                        span,
                        kind: TirExprKind::Literal(Literal::Int(7)),
                    },
                    transparent_scopes: Vec::new(),
                })],
            })],
            top_level_stmts: Vec::new(),
            comptime_fns: Vec::new(),
            reexports: vec![TirReexport {
                owner: ScopeOwner::File(FileId::new(0)),
                target: DefId(1),
                alias: alias_sym,
                from_file: None,
                is_namespace: false,
            }],
            local_tys: fx_index_map(),
        };

        let out = emit_module(&module, &mut tys, &interner);
        assert!(
            out.code.contains("export async function publicWork()"),
            "{}",
            out.code
        );
        assert!(
            out.code
                .contains("export { Inner__work as $yuzu_async_1 };"),
            "{}",
            out.code
        );
    }
}
