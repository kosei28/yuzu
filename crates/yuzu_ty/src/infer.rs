//! Bidirectional type inference, generic instantiation, Rémy row spread/field/variant
//! checking, opaque boundary enforcement, guarded recursion check, and TIR construction.

use yuzu_base::{
    FileId, FxIndexMap, FxIndexSet, Interner, Span, Symbol, fx_index_map, fx_index_set,
};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::*;
use yuzu_resolve::{
    DefId, DefKind, LocalId, PrimTy, Res, ResolvedFile, ResolvedProject, ScopeOwner, StdBuiltinFn,
    StdBuiltinType, TypeParamId,
};

use crate::comptime_api::{
    ComptimeEngine, ComptimeEnv, ComptimeHost, ComptimeValue, NoopComptimeEngine, SpecializeKey,
    SpecializeReserve, SpecializedFnInfo,
};
use crate::const_order::analyze_module_consts;
use crate::tir::*;
use crate::ty::{
    AliasDefInfo, CanonTy, EffectAbi, EffectRow, EffectTail, GenericArg, OpaqueDefInfo, RecordRow,
    RowKind, RowTail, RowVarId, TyId, TyInterner, TyKind, VariantRow,
};
use crate::unify::{RowLacksConflict, UnifyCtx, UnifyTable};

/// Output of type checking a single resolved module.
#[derive(Clone, Debug)]
pub struct CheckOutput {
    pub tys: TyInterner,
    pub tir: TirModule,
    pub diagnostics: Vec<Diagnostic>,
}

/// Runtime Effect ABI signature of a function value for calling-convention adaptation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct FnRuntimeAbi {
    pub(crate) is_async: bool,
    pub(crate) abi: EffectAbi,
    pub(crate) param_abis: Vec<Option<(EffectAbi, usize)>>,
    pub(crate) ret_abi: Option<(EffectAbi, usize)>,
}

#[derive(Clone, Debug)]
pub(crate) struct FnScheme {
    pub(crate) ty: TyId,
    pub(crate) type_params: Vec<TypeParamId>,
    pub(crate) param_lacks: FxIndexMap<TypeParamId, FxIndexSet<Symbol>>,
    pub(crate) row_kinds: FxIndexMap<TypeParamId, RowKind>,
    pub(crate) effect_params: FxIndexSet<TypeParamId>,
    /// Effect row params (`..E`) appearing inside a compound container or deeply nested function
    /// (`fn_depth >= 2`), which must remain pinned to `WithCtx` ABI at instantiation sites.
    pub(crate) container_effect_params: FxIndexSet<TypeParamId>,
    pub(crate) runtime_abi: FnRuntimeAbi,
}

/// Ambient effect & async context tracked per function / closure / `provide` / `try` scope.
#[derive(Clone, Debug)]
struct AmbientEffects {
    /// Required `Ask` record fields accumulated in the current scope.
    ask_fields: FxIndexMap<Symbol, (TyId, Span)>,
    /// Known `Ask` field types from enclosing function signature or `provide` block
    /// (allows immediate method/field/async-call resolution on `perform Ask()` destructuring).
    known_ask_fields: FxIndexMap<Symbol, TyId>,
    /// Open polymorphic `Ask` record tails required in this scope (`Ask<{ ..R }>`).
    ask_open_tails: Vec<(RowTail, Span)>,
    /// Open record row inference variables created by `perform Ask()` in this scope.
    ask_capture_vars: Vec<(RowVarId, Span)>,
    /// Span of the first `perform Ask()` (or call requiring `Ask<{}>`) in this scope.
    performed_ask_span: Option<Span>,
    /// Raised `Throw` variant tags accumulated in the current scope.
    throw_cases: FxIndexMap<Symbol, (Option<TyId>, Span)>,
    /// Open polymorphic variant tails thrown in this scope (e.g. rethrowing `[..Rest]`).
    throw_open_tails: Vec<(RowTail, Span)>,
    /// Open variant row inference variables created by `throw` / `await` on inferred types.
    throw_capture_vars: Vec<(RowVarId, Span)>,
    /// Unconstrained generic error type parameters propagated via `await Task<T, E>`.
    throw_ty_params: Vec<(TypeParamId, Span)>,
    /// Abstract effect row tails (`..E` / `..?e`) propagated from called functions.
    poly_tails: Vec<(EffectTail, Span)>,
    /// Whether `await` is allowed in this scope (`async fn`, `async` closure).
    is_async_ctx: bool,
    /// Whether `$ctx` is bound at runtime in this scope.
    has_runtime_ctx: bool,
}

impl AmbientEffects {
    fn new(is_async_ctx: bool, has_runtime_ctx: bool) -> Self {
        Self {
            ask_fields: fx_index_map(),
            known_ask_fields: fx_index_map(),
            ask_open_tails: Vec::new(),
            ask_capture_vars: Vec::new(),
            performed_ask_span: None,
            throw_cases: fx_index_map(),
            throw_open_tails: Vec::new(),
            throw_capture_vars: Vec::new(),
            throw_ty_params: Vec::new(),
            poly_tails: Vec::new(),
            is_async_ctx,
            has_runtime_ctx,
        }
    }
}

/// Type check a single standalone module (convenience wrapper over [`check_project`]).
#[must_use]
pub fn check_module(
    hir: &ModuleHir,
    resolved: &ResolvedProject,
    interner: &mut Interner,
) -> CheckOutput {
    let mut noop = NoopComptimeEngine::default();
    check_module_with_comptime(hir, resolved, interner, &mut noop)
}

/// Type check a single standalone module with an injected [`ComptimeEngine`].
#[must_use]
pub fn check_module_with_comptime(
    hir: &ModuleHir,
    resolved: &ResolvedProject,
    interner: &mut Interner,
    comptime: &mut dyn ComptimeEngine,
) -> CheckOutput {
    let mut hirs = fx_index_map();
    hirs.insert(hir.file, hir);
    let mut proj = check_project_with_comptime(&hirs, resolved, interner, comptime);
    let tir = proj.modules.shift_remove(&hir.file).unwrap_or(TirModule {
        file: hir.file,
        items: Vec::new(),
        comptime_fns: Vec::new(),
        reexports: Vec::new(),
        local_tys: fx_index_map(),
    });
    CheckOutput {
        tys: proj.tys,
        tir,
        diagnostics: proj.diagnostics,
    }
}

/// Type check all files in a [`ResolvedProject`] in topological order.
#[must_use]
pub fn check_project(
    hirs: &FxIndexMap<FileId, &ModuleHir>,
    resolved: &ResolvedProject,
    interner: &mut Interner,
) -> TirProject {
    let mut noop = NoopComptimeEngine::default();
    check_project_with_comptime(hirs, resolved, interner, &mut noop)
}

/// Type check all files in a [`ResolvedProject`] with an injected [`ComptimeEngine`].
#[must_use]
pub fn check_project_with_comptime(
    hirs: &FxIndexMap<FileId, &ModuleHir>,
    resolved: &ResolvedProject,
    interner: &mut Interner,
    comptime: &mut dyn ComptimeEngine,
) -> TirProject {
    let mut tys = TyInterner::new();
    for tp in &resolved.type_params {
        tys.type_param_names.insert(tp.id, tp.name);
    }

    let next_spec_def_id = u32::try_from(resolved.defs.len()).unwrap_or(u32::MAX / 2);
    let mut state = ProjectTypeState {
        tys,
        def_tys: fx_index_map(),
        fn_schemes: fx_index_map(),
        diagnostics: Vec::new(),
        next_spec_def_id,
        comptime_fns: fx_index_set(),
        comptime_type_fns: fx_index_map(),
        shorthand_record_exprs: fx_index_map(),
    };
    let mut modules = fx_index_map();

    for &file_id in &resolved.order {
        let Some(&hir) = hirs.get(&file_id) else {
            continue;
        };
        let Some(rf) = resolved.files.get(&file_id) else {
            continue;
        };

        // Reserve synthetic LocalIds strictly above EVERY file's original LocalIds so cross-file
        // comptime specialization never collides `fresh_lid` with `target_rf`'s `orig_lid`s.
        let max_file_locals = resolved
            .files
            .values()
            .map(|f| f.locals.len())
            .max()
            .unwrap_or(0);
        let next_synth_local = u32::try_from(max_file_locals).unwrap_or(u32::MAX / 2);
        let mut checker = Checker {
            hirs,
            output_file: file_id,
            hir,
            resolved,
            rf,
            interner,
            state: &mut state,
            unify: UnifyTable::new(),
            alias_exprs: fx_index_map(),
            opaque_exprs: fx_index_map(),
            recursive_aliases: fx_index_set(),
            unguarded_bad: fx_index_set(),
            resolving_aliases: fx_index_set(),
            local_tys: fx_index_map(),
            local_fn_abis: fx_index_map(),
            transparent_scopes: fx_index_set(),
            current_param_lacks: fx_index_map(),
            current_ret_ty: None,
            loop_depth: 0,
            ambient: AmbientEffects::new(false, false),
            comptime,
            comptime_env: ComptimeEnv::new(),
            specialized_fns: Vec::new(),
            next_synth_local,
            in_comptime_fn_def: false,
            structural_body_expr: None,
            spec_depth: 0,
            spec_scc_stack: Vec::new(),
            effect_barrier_depth: 0,
            spec_barrier_depth: fx_index_map(),
            spec_hit_unfinalized: false,
            same_file_item_by_def: fx_index_map(),
            checking_defs: fx_index_set(),
            checked_defs: fx_index_set(),
            prechecked_consts: fx_index_map(),
            prechecked_fns: fx_index_map(),
            comptime_tir_fns: Vec::new(),
            pending_dict_key_checks: Vec::new(),
        };
        checker.transparent_scopes.insert(ScopeOwner::File(file_id));

        checker.collect_type_decls(&hir.root_items);
        checker.check_guarded_recursion();
        checker.collect_signatures(&hir.root_items);
        // Pre-check all `comptime fn` bodies first so 1-field shorthand `{ x }` records are
        // disambiguated before any `const` or runtime caller invokes CTFE (regardless of item order).
        checker.check_comptime_fn_defs(&hir.root_items);
        let mut tir_items = checker.check_items(&hir.root_items);
        let spec_fns = std::mem::take(&mut checker.specialized_fns);
        for mut sf in spec_fns {
            checker.normalize_tir_expr(&mut sf.body);
            tir_items.push(TirItem::Fn(sf));
        }
        let mut comptime_fns = std::mem::take(&mut checker.comptime_tir_fns);
        for cf in &mut comptime_fns {
            checker.normalize_tir_expr(&mut cf.body);
        }
        checker.check_module_const_cycles(&tir_items);

        let mut norm_locals = fx_index_map();
        for (&lid, &lty) in &checker.local_tys {
            let norm = checker.unify.normalize(&mut checker.state.tys, lty);
            norm_locals.insert(lid, norm);
        }

        let reexports = rf
            .reexports
            .iter()
            .filter(|r| {
                r.visibility == Visibility::Public
                    && !state.comptime_fns.contains(&r.target_id)
                    && !state.comptime_type_fns.contains_key(&r.target_id)
                    && matches!(
                        r.target_kind,
                        DefKind::Fn
                            | DefKind::ExternFn
                            | DefKind::Const
                            | DefKind::Mod
                            | DefKind::FileMod
                    )
            })
            .map(|r| TirReexport {
                owner: r.owner,
                target: r.target_id,
                alias: r.alias,
                from_file: r.from_file,
                is_namespace: r.is_namespace,
            })
            .collect();

        modules.insert(
            file_id,
            TirModule {
                file: file_id,
                items: tir_items,
                comptime_fns,
                reexports,
                local_tys: norm_locals,
            },
        );
    }

    TirProject {
        order: resolved.order.clone(),
        tys: state.tys,
        modules,
        diagnostics: state.diagnostics,
    }
}

pub(crate) struct ProjectTypeState {
    pub(crate) tys: TyInterner,
    pub(crate) def_tys: FxIndexMap<DefId, TyId>,
    pub(crate) fn_schemes: FxIndexMap<DefId, FnScheme>,
    pub(crate) diagnostics: Vec<Diagnostic>,
    pub(crate) next_spec_def_id: u32,
    pub(crate) comptime_fns: FxIndexSet<DefId>,
    pub(crate) comptime_type_fns: FxIndexMap<DefId, (FileId, ItemId)>,
    pub(crate) shorthand_record_exprs: FxIndexMap<(FileId, ExprId), Symbol>,
}

struct RowConstraintAcc<'a> {
    lacks: &'a mut FxIndexMap<TypeParamId, FxIndexSet<Symbol>>,
    kinds: &'a mut FxIndexMap<TypeParamId, RowKind>,
    eff_params: &'a mut FxIndexSet<TypeParamId>,
    container_eff_params: &'a mut FxIndexSet<TypeParamId>,
    seen: FxIndexSet<(TyId, bool, u8)>,
    visited_aliases: FxIndexSet<DefId>,
}

type SpecSccEntry = (SpecializeKey, DefId, usize);
type SpecSccFrame = (u32, u32, Vec<SpecSccEntry>);

/// Heap-boxed saved checker state during recursive `fn<comptime T: type>` specialization
/// to keep debug stack frames small at deep specialization depths.
struct SpecSavedCtx<'a> {
    hir: &'a ModuleHir,
    rf: &'a ResolvedFile,
    comptime_env: ComptimeEnv,
    transparent_scopes: FxIndexSet<ScopeOwner>,
    param_lacks: FxIndexMap<TypeParamId, FxIndexSet<Symbol>>,
    ret_ty: Option<TyId>,
    loop_depth: u32,
    in_comptime_fn_def: bool,
    hit_unfinalized: bool,
    local_tys: FxIndexMap<LocalId, TyId>,
    local_fn_abis: FxIndexMap<LocalId, FnRuntimeAbi>,
    ambient: AmbientEffects,
    structural_body_expr: Option<ExprId>,
    synth_start: u32,
    pending_dict_key_checks: Vec<(TyId, Span)>,
}

pub(crate) struct Checker<'a> {
    pub(crate) hirs: &'a FxIndexMap<FileId, &'a ModuleHir>,
    /// The file currently receiving emitted `TirItem`s and specialized helper functions.
    /// Remains constant even when `self.hir` temporarily switches to another file's template.
    pub(crate) output_file: FileId,
    pub(crate) hir: &'a ModuleHir,
    pub(crate) resolved: &'a ResolvedProject,
    pub(crate) rf: &'a ResolvedFile,
    pub(crate) interner: &'a mut Interner,
    pub(crate) state: &'a mut ProjectTypeState,
    pub(crate) unify: UnifyTable,
    alias_exprs: FxIndexMap<DefId, (TypeExprId, Span)>,
    opaque_exprs: FxIndexMap<DefId, (TypeExprId, Span)>,
    recursive_aliases: FxIndexSet<DefId>,
    unguarded_bad: FxIndexSet<DefId>,
    resolving_aliases: FxIndexSet<DefId>,
    pub(crate) local_tys: FxIndexMap<LocalId, TyId>,
    /// Runtime Effect ABI preserved for local variables bound to effect-polymorphic function values.
    local_fn_abis: FxIndexMap<LocalId, FnRuntimeAbi>,
    pub(crate) transparent_scopes: FxIndexSet<ScopeOwner>,
    current_param_lacks: FxIndexMap<TypeParamId, FxIndexSet<Symbol>>,
    current_ret_ty: Option<TyId>,
    loop_depth: u32,
    ambient: AmbientEffects,
    pub(crate) comptime: &'a mut dyn ComptimeEngine,
    pub(crate) comptime_env: ComptimeEnv,
    pub(crate) specialized_fns: Vec<TirFn>,
    pub(crate) next_synth_local: u32,
    in_comptime_fn_def: bool,
    structural_body_expr: Option<ExprId>,
    spec_depth: u32,
    spec_scc_stack: Vec<SpecSccFrame>,
    effect_barrier_depth: u32,
    spec_barrier_depth: FxIndexMap<DefId, u32>,
    spec_hit_unfinalized: bool,
    same_file_item_by_def: FxIndexMap<DefId, ItemId>,
    pub(crate) checking_defs: FxIndexSet<DefId>,
    checked_defs: FxIndexSet<DefId>,
    prechecked_consts: FxIndexMap<DefId, TirConst>,
    prechecked_fns: FxIndexMap<DefId, TirFn>,
    comptime_tir_fns: Vec<TirFn>,
    /// Deferred `Dict<K, V>` key validity checks flushed at the end of each checked body while
    /// its `transparent_scopes` are still active.
    pending_dict_key_checks: Vec<(TyId, Span)>,
}

impl Checker<'_> {
    fn collect_type_decls(&mut self, items: &[ItemId]) {
        for &item_id in items {
            let span = self.hir.source_map.item_span(item_id);
            match &self.hir.items[item_id].kind {
                ItemKind::Mod(m) => self.collect_type_decls(&m.items),
                ItemKind::TypeAlias(t) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        self.alias_exprs.insert(def_id, (t.ty, span));
                    }
                }
                ItemKind::OpaqueType(o) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        self.opaque_exprs.insert(def_id, (o.underlying, span));
                        let def_info = &self.resolved.defs[def_id.0 as usize];
                        let Some(name) = def_info.name.symbol() else {
                            continue;
                        };
                        let type_params = self
                            .resolved
                            .item_type_params
                            .get(&def_id)
                            .cloned()
                            .unwrap_or_default();
                        let placeholder = self.state.tys.error;
                        self.state.tys.opaque_defs.insert(
                            def_id,
                            OpaqueDefInfo {
                                def_id,
                                name,
                                owner: def_info.owner,
                                type_params,
                                underlying: placeholder,
                            },
                        );
                    }
                }
                ItemKind::ExternType(_) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id)
                        && let Some(name) = self.resolved.defs[def_id.0 as usize].name.symbol()
                    {
                        self.state.tys.extern_names.insert(def_id, name);
                    }
                }
                _ => {}
            }
        }
    }

    /// Detect unguarded cyclic `type` / `opaque type` declarations (`E0330`) and mark guarded
    /// recursive `type` aliases (such as `Json::Value`) for lazy `TyKind::Alias` representation.
    fn check_guarded_recursion(&mut self) {
        // 1. Build unguarded adjacency (direct TypeExpr::Path without crossing constructors)
        let mut unguarded_edges: FxIndexMap<DefId, Vec<DefId>> = fx_index_map();
        let mut all_alias_edges: FxIndexMap<DefId, Vec<DefId>> = fx_index_map();

        for (&def_id, &(ty_id, _)) in &self.alias_exprs {
            let mut ung = Vec::new();
            let mut all = Vec::new();
            self.collect_type_deps(ty_id, false, &mut ung, &mut all);
            unguarded_edges.insert(def_id, ung);
            all_alias_edges.insert(def_id, all);
        }
        for (&def_id, &(ty_id, _)) in &self.opaque_exprs {
            let mut ung = Vec::new();
            let mut all = Vec::new();
            self.collect_type_deps(ty_id, false, &mut ung, &mut all);
            unguarded_edges.insert(def_id, ung);
        }

        // Check unguarded cycles (E0330)
        let all_defs: Vec<DefId> = unguarded_edges.keys().copied().collect();
        for start in all_defs {
            if self.can_reach(start, start, &unguarded_edges) {
                self.unguarded_bad.insert(start);
                let span = self
                    .alias_exprs
                    .get(&start)
                    .or_else(|| self.opaque_exprs.get(&start))
                    .map_or_else(|| self.resolved.defs[start.0 as usize].span, |&(_, s)| s);
                let name = self.resolved.defs[start.0 as usize]
                    .name
                    .display(self.interner)
                    .into_owned();
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0330,
                        format!("unguarded cyclic type alias `{name}`"),
                    )
                    .with_primary_label(span, "type cycles without a constructor guard")
                    .with_note("recursive type aliases must pass through a variant, record, tuple, Array, Dict, Task, or function constructor"),
                );
            }
        }

        // Identify guarded recursive aliases (reachable from self in full alias graph)
        let alias_defs: Vec<DefId> = self.alias_exprs.keys().copied().collect();
        for start in alias_defs {
            if !self.unguarded_bad.contains(&start)
                && self.can_reach(start, start, &all_alias_edges)
            {
                self.recursive_aliases.insert(start);
                let def_info = &self.resolved.defs[start.0 as usize];
                let Some(name) = def_info.name.symbol() else {
                    continue;
                };
                let type_params = self
                    .resolved
                    .item_type_params
                    .get(&start)
                    .cloned()
                    .unwrap_or_default();
                let placeholder = self.state.tys.error;
                self.state.tys.alias_defs.insert(
                    start,
                    AliasDefInfo {
                        def_id: start,
                        name,
                        type_params,
                        target: placeholder,
                        is_recursive: true,
                    },
                );
            }
        }
    }

    fn collect_type_deps(
        &self,
        ty_id: TypeExprId,
        guarded: bool,
        unguarded_out: &mut Vec<DefId>,
        all_out: &mut Vec<DefId>,
    ) {
        match &self.hir.types[ty_id] {
            TypeExpr::Path { args, .. } => {
                if let Some(&Res::Def(kind, target)) = self.rf.type_res.get(&ty_id) {
                    if matches!(kind, DefKind::TypeAlias | DefKind::OpaqueType) {
                        if !guarded {
                            unguarded_out.push(target);
                        }
                        if kind == DefKind::TypeAlias {
                            all_out.push(target);
                        }
                    }
                    let arg_guarded = guarded || matches!(kind, DefKind::ExternType);
                    for arg in args {
                        if let TypeArg::Type(t) = arg {
                            self.collect_type_deps(*t, arg_guarded, unguarded_out, all_out);
                        }
                    }
                } else {
                    // Builtin containers (Array, Dict, Task, Option, Result) act as guards!
                    let arg_guarded = guarded
                        || matches!(
                            self.rf.type_res.get(&ty_id),
                            Some(Res::Prim(
                                PrimTy::Array
                                    | PrimTy::Dict
                                    | PrimTy::Task
                                    | PrimTy::Option
                                    | PrimTy::Result
                            ))
                        );
                    for arg in args {
                        if let TypeArg::Type(t) = arg {
                            self.collect_type_deps(*t, arg_guarded, unguarded_out, all_out);
                        }
                    }
                }
            }
            TypeExpr::Tuple(elems) => {
                for &e in elems {
                    self.collect_type_deps(e, true, unguarded_out, all_out);
                }
            }
            TypeExpr::Record { fields, .. } => {
                for &(_, fty) in fields {
                    self.collect_type_deps(fty, true, unguarded_out, all_out);
                }
            }
            TypeExpr::Variant { cases, .. } => {
                for &(_, p) in cases {
                    if let Some(pty) = p {
                        self.collect_type_deps(pty, true, unguarded_out, all_out);
                    }
                }
            }
            TypeExpr::Fn {
                params,
                ret,
                effects,
                ..
            } => {
                for &p in params {
                    self.collect_type_deps(p, true, unguarded_out, all_out);
                }
                self.collect_type_deps(*ret, true, unguarded_out, all_out);
                for eff in effects {
                    match eff {
                        EffectItem::Ask(t) | EffectItem::Throw(t) => {
                            self.collect_type_deps(*t, true, unguarded_out, all_out);
                        }
                        EffectItem::RowVar(_) => {}
                    }
                }
            }
            TypeExpr::Unit | TypeExpr::Error => {}
        }
    }

    fn can_reach(&self, start: DefId, goal: DefId, edges: &FxIndexMap<DefId, Vec<DefId>>) -> bool {
        let mut stack = Vec::new();
        let mut visited = fx_index_set();
        if let Some(nexts) = edges.get(&start) {
            stack.extend(nexts.iter().copied());
        }
        while let Some(cur) = stack.pop() {
            if cur == goal {
                return true;
            }
            if !visited.insert(cur) {
                continue;
            }
            if let Some(nexts) = edges.get(&cur) {
                stack.extend(nexts.iter().copied());
            }
        }
        false
    }

    fn resolve_alias_target(&mut self, def_id: DefId) -> TyId {
        if self.unguarded_bad.contains(&def_id) {
            return self.state.tys.error;
        }
        if let Some(info) = self.state.tys.alias_defs.get(&def_id)
            && info.target != self.state.tys.error
        {
            return info.target;
        }
        if !self.resolving_aliases.insert(def_id) {
            let span = self
                .alias_exprs
                .get(&def_id)
                .map_or_else(|| self.resolved.defs[def_id.0 as usize].span, |&(_, s)| s);
            let name = self.resolved.defs[def_id.0 as usize]
                .name
                .display(self.interner)
                .into_owned();
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0330,
                    format!("cyclic type alias `{name}` could not be resolved"),
                )
                .with_primary_label(span, "cyclic type alias"),
            );
            return self.state.tys.error;
        }
        let target = if let Some(&(ty_expr_id, _)) = self.alias_exprs.get(&def_id) {
            self.lower_type_expr(ty_expr_id)
        } else {
            self.state.tys.error
        };
        self.resolving_aliases.shift_remove(&def_id);

        let def_info = &self.resolved.defs[def_id.0 as usize];
        let type_params = self
            .resolved
            .item_type_params
            .get(&def_id)
            .cloned()
            .unwrap_or_default();
        let is_recursive = self.recursive_aliases.contains(&def_id);
        if let Some(name) = def_info.name.symbol() {
            self.state.tys.alias_defs.insert(
                def_id,
                AliasDefInfo {
                    def_id,
                    name,
                    type_params,
                    target,
                    is_recursive,
                },
            );
        }
        target
    }

    fn collect_signatures(&mut self, items: &[ItemId]) {
        for &item_id in items {
            match &self.hir.items[item_id].kind {
                ItemKind::Mod(m) => {
                    if let Some(&mod_def) = self.rf.item_defs.get(&item_id) {
                        let scope = ScopeOwner::InlineMod(mod_def);
                        let inserted = self.transparent_scopes.insert(scope);
                        self.collect_signatures(&m.items);
                        if inserted {
                            self.transparent_scopes.shift_remove(&scope);
                        }
                    } else {
                        self.collect_signatures(&m.items);
                    }
                }
                ItemKind::TypeAlias(_) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        self.resolve_alias_target(def_id);
                    }
                }
                ItemKind::OpaqueType(o) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        let underlying = if self.unguarded_bad.contains(&def_id) {
                            self.state.tys.error
                        } else {
                            self.lower_type_expr(o.underlying)
                        };
                        if let Some(info) = self.state.tys.opaque_defs.get_mut(&def_id) {
                            info.underlying = underlying;
                        }
                    }
                }
                ItemKind::Const(c) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        self.same_file_item_by_def.insert(def_id, item_id);
                        let ty = self.lower_type_expr(c.ty);
                        self.state.def_tys.insert(def_id, ty);
                    }
                }
                ItemKind::Fn(f) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        self.same_file_item_by_def.insert(def_id, item_id);
                        let span = self.hir.source_map.item_span(item_id);
                        if f.kind == FnKind::Comptime {
                            self.state.comptime_fns.insert(def_id);
                            if !f.sig.effects.is_empty() {
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0503,
                                        "`comptime fn` must be pure and cannot declare effects",
                                    )
                                    .with_primary_label(
                                        span,
                                        "effects are forbidden on `comptime fn`",
                                    ),
                                );
                            }
                        }
                        let params: Vec<TyId> = f
                            .sig
                            .params
                            .iter()
                            .map(|p| self.lower_type_expr(p.ty))
                            .collect();
                        let ret = self.lower_type_expr(f.sig.ret_ty);
                        let effects = self.lower_effects(&f.sig.effects, span);
                        let abi = effects.abi();
                        let runtime_abi =
                            self.build_runtime_abi(f.kind == FnKind::Async, abi, &params, ret);
                        let fn_ty = self.state.tys.alloc(TyKind::Fn {
                            is_async: f.kind == FnKind::Async,
                            params,
                            ret,
                            effects,
                        });
                        self.state.def_tys.insert(def_id, fn_ty);

                        let type_params = self
                            .resolved
                            .item_type_params
                            .get(&def_id)
                            .cloned()
                            .unwrap_or_default();
                        let has_comptime_type_param = type_params.iter().any(|tp| {
                            self.resolved.type_params[tp.0 as usize].kind
                                == TypeParamKind::ComptimeType
                        });
                        if has_comptime_type_param {
                            if f.kind == FnKind::Comptime {
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0503,
                                        "`comptime fn` cannot declare `comptime T: type` parameters",
                                    )
                                    .with_primary_label(
                                        span,
                                        "use `fn<comptime T: type>` for compile-time type specialization",
                                    ),
                                );
                            } else {
                                self.state
                                    .comptime_type_fns
                                    .insert(def_id, (self.hir.file, item_id));
                            }
                        }
                        let mut param_lacks = fx_index_map();
                        let mut row_kinds = fx_index_map();
                        let mut effect_params = fx_index_set();
                        let mut container_effect_params = fx_index_set();
                        self.collect_row_constraints(
                            fn_ty,
                            &mut param_lacks,
                            &mut row_kinds,
                            &mut effect_params,
                            &mut container_effect_params,
                        );
                        self.state.fn_schemes.insert(
                            def_id,
                            FnScheme {
                                ty: fn_ty,
                                type_params,
                                param_lacks,
                                row_kinds,
                                effect_params,
                                container_effect_params,
                                runtime_abi,
                            },
                        );
                    }
                }
                ItemKind::ExternBlock(eb) => {
                    for (idx, ef) in eb.fns.iter().enumerate() {
                        if let Some(&def_id) = self.rf.extern_fn_defs.get(&(item_id, idx)) {
                            let span = Span::new(self.hir.file, ef.range);
                            let params: Vec<TyId> = ef
                                .sig
                                .params
                                .iter()
                                .map(|p| self.lower_type_expr(p.ty))
                                .collect();
                            let ret = self.lower_type_expr(ef.sig.ret_ty);
                            let effects = self.lower_effects(&ef.sig.effects, span);
                            let abi = effects.abi();
                            let runtime_abi =
                                self.build_runtime_abi(ef.is_async, abi, &params, ret);
                            let fn_ty = self.state.tys.alloc(TyKind::Fn {
                                is_async: ef.is_async,
                                params,
                                ret,
                                effects,
                            });
                            self.state.def_tys.insert(def_id, fn_ty);

                            let type_params = self
                                .resolved
                                .item_type_params
                                .get(&def_id)
                                .cloned()
                                .unwrap_or_default();
                            let mut param_lacks = fx_index_map();
                            let mut row_kinds = fx_index_map();
                            let mut effect_params = fx_index_set();
                            let mut container_effect_params = fx_index_set();
                            self.collect_row_constraints(
                                fn_ty,
                                &mut param_lacks,
                                &mut row_kinds,
                                &mut effect_params,
                                &mut container_effect_params,
                            );
                            self.state.fn_schemes.insert(
                                def_id,
                                FnScheme {
                                    ty: fn_ty,
                                    type_params,
                                    param_lacks,
                                    row_kinds,
                                    effect_params,
                                    container_effect_params,
                                    runtime_abi,
                                },
                            );
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn build_runtime_abi(
        &mut self,
        is_async: bool,
        abi: EffectAbi,
        params: &[TyId],
        ret: TyId,
    ) -> FnRuntimeAbi {
        let param_abis = params
            .iter()
            .map(|&p| {
                let head = self.expand_head(p);
                match self.state.tys.get(head) {
                    TyKind::Fn {
                        params: fp,
                        effects,
                        ..
                    } => Some((self.unify.effect_row_abi(effects), fp.len())),
                    _ => None,
                }
            })
            .collect();
        let ret_head = self.expand_head(ret);
        let ret_abi = match self.state.tys.get(ret_head) {
            TyKind::Fn {
                params: rp,
                effects,
                ..
            } => Some((self.unify.effect_row_abi(effects), rp.len())),
            _ => None,
        };
        FnRuntimeAbi {
            is_async,
            abi,
            param_abis,
            ret_abi,
        }
    }

    fn lower_effects(&mut self, items: &[EffectItem], span: Span) -> EffectRow {
        let mut ask: Option<RecordRow> = None;
        let mut throw: Option<VariantRow> = None;
        let mut tail = EffectTail::Closed;

        for item in items {
            match item {
                EffectItem::Ask(ty_expr) => {
                    let tspan = self.hir.source_map.type_span(*ty_expr);
                    let ty = self.lower_type_expr(*ty_expr);
                    let head = self.expand_head(ty);
                    match self.state.tys.get(head).clone() {
                        TyKind::Record(row) => {
                            let flat = self.unify.normalize_record_row(&row);
                            match &mut ask {
                                Some(cur) => {
                                    for (k, v) in flat.fields {
                                        if let Some(&prev) = cur.fields.get(&k) {
                                            self.unify_in_container(prev, v, tspan);
                                        } else {
                                            cur.fields.insert(k, v);
                                        }
                                    }
                                    if cur.tail == RowTail::Closed {
                                        cur.tail = flat.tail;
                                    } else if flat.tail != RowTail::Closed && flat.tail != cur.tail
                                    {
                                        self.state.diagnostics.push(
                                            Diagnostic::error(
                                                ErrorCode::E0300,
                                                "effect clause cannot combine multiple distinct `Ask` row tails",
                                            )
                                            .with_primary_label(tspan, "conflicting `Ask` row tail"),
                                        );
                                    }
                                }
                                None => ask = Some(flat),
                            }
                        }
                        TyKind::Error => {}
                        _ => {
                            let found = self.state.tys.display(head, self.interner);
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    format!("`Ask` effect requires a record type, found `{found}`"),
                                )
                                .with_primary_label(tspan, "expected record type"),
                            );
                        }
                    }
                }
                EffectItem::Throw(ty_expr) => {
                    let tspan = self.hir.source_map.type_span(*ty_expr);
                    let ty = self.lower_type_expr(*ty_expr);
                    let head = self.expand_head(ty);
                    match self.state.tys.get(head).clone() {
                        TyKind::Never | TyKind::Error => {}
                        TyKind::Variant(row) => {
                            let flat = self.unify.normalize_variant_row(&row);
                            match &mut throw {
                                Some(cur) => {
                                    for (tag, payload) in flat.cases {
                                        if let Some(&prev) = cur.cases.get(&tag) {
                                            match (prev, payload) {
                                                (Some(t1), Some(t2)) => {
                                                    self.unify_in_container(t1, t2, tspan)
                                                }
                                                (None, None) => {}
                                                _ => {
                                                    self.state.diagnostics.push(
                                                        Diagnostic::error(
                                                            ErrorCode::E0312,
                                                            format!(
                                                                "variant tag `#{}` payload mismatch in `Throw` effect",
                                                                self.interner.resolve(tag)
                                                            ),
                                                        )
                                                        .with_primary_label(tspan, "payload mismatch"),
                                                    );
                                                }
                                            }
                                        } else {
                                            cur.cases.insert(tag, payload);
                                        }
                                    }
                                    if cur.tail == RowTail::Closed {
                                        cur.tail = flat.tail;
                                    } else if flat.tail != RowTail::Closed && flat.tail != cur.tail
                                    {
                                        self.state.diagnostics.push(
                                            Diagnostic::error(
                                                ErrorCode::E0300,
                                                "effect clause cannot combine multiple distinct `Throw` row tails",
                                            )
                                            .with_primary_label(tspan, "conflicting `Throw` row tail"),
                                        );
                                    }
                                }
                                None => throw = Some(flat),
                            }
                        }
                        _ => {
                            let found = self.state.tys.display(head, self.interner);
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    format!(
                                        "`Throw` effect requires a variant type, found `{found}`"
                                    ),
                                )
                                .with_primary_label(tspan, "expected variant type"),
                            );
                        }
                    }
                }
                EffectItem::RowVar(row_use) => {
                    if let Some(tp) = self.rf.row_uses.get(row_use).copied() {
                        if tail != EffectTail::Closed {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    "effect clause cannot have more than one effect row variable",
                                )
                                .with_primary_label(span, "duplicate effect row tail"),
                            );
                        }
                        tail = EffectTail::Param(tp);
                    } else {
                        tail = EffectTail::Error;
                    }
                }
            }
        }

        EffectRow::new(ask, throw, tail)
    }

    fn collect_row_constraints(
        &mut self,
        ty: TyId,
        lacks: &mut FxIndexMap<TypeParamId, FxIndexSet<Symbol>>,
        kinds: &mut FxIndexMap<TypeParamId, RowKind>,
        eff_params: &mut FxIndexSet<TypeParamId>,
        container_eff_params: &mut FxIndexSet<TypeParamId>,
    ) {
        let mut acc = RowConstraintAcc {
            lacks,
            kinds,
            eff_params,
            container_eff_params,
            seen: fx_index_set(),
            visited_aliases: fx_index_set(),
        };
        self.collect_row_constraints_inner(ty, false, 0, &mut acc);
    }

    fn collect_row_constraints_inner(
        &mut self,
        ty: TyId,
        in_container: bool,
        fn_depth: u32,
        acc: &mut RowConstraintAcc<'_>,
    ) {
        let depth_bucket = u8::try_from(fn_depth.min(2)).unwrap_or(2);
        if !acc.seen.insert((ty, in_container, depth_bucket)) {
            return;
        }
        match self.state.tys.get(ty).clone() {
            TyKind::Tuple(elems) => {
                for e in elems {
                    self.collect_row_constraints_inner(e, true, fn_depth, acc);
                }
            }
            TyKind::Array(e) => {
                self.collect_row_constraints_inner(e, true, fn_depth, acc);
            }
            TyKind::Dict(k, v) => {
                self.collect_row_constraints_inner(k, true, fn_depth, acc);
                self.collect_row_constraints_inner(v, true, fn_depth, acc);
            }
            TyKind::Task { ok, err } => {
                self.collect_row_constraints_inner(ok, true, fn_depth, acc);
                self.collect_row_constraints_inner(err, true, fn_depth, acc);
            }
            TyKind::Record(row) => {
                if let RowTail::Param(tp) = row.tail {
                    acc.kinds.insert(tp, RowKind::Record);
                    acc.lacks
                        .entry(tp)
                        .or_insert_with(fx_index_set)
                        .extend(row.fields.keys().copied());
                }
                for v in row.fields.values().copied() {
                    self.collect_row_constraints_inner(v, true, fn_depth, acc);
                }
            }
            TyKind::Variant(row) => {
                if let RowTail::Param(tp) = row.tail {
                    acc.kinds.insert(tp, RowKind::Variant);
                    acc.lacks
                        .entry(tp)
                        .or_insert_with(fx_index_set)
                        .extend(row.cases.keys().copied());
                }
                for v in row.cases.values().flatten().copied() {
                    self.collect_row_constraints_inner(v, true, fn_depth, acc);
                }
            }
            TyKind::Fn {
                is_async,
                params,
                ret,
                effects,
            } => {
                for p in params {
                    self.collect_row_constraints_inner(p, in_container, fn_depth + 1, acc);
                }
                // An `async fn`'s return value is wrapped in `Task<ret, err>` (`Promise`), so
                // any function inside `ret` resides inside a container and must keep `WithCtx`.
                self.collect_row_constraints_inner(
                    ret,
                    in_container || is_async,
                    fn_depth + 1,
                    acc,
                );
                if let Some(ask) = &effects.ask {
                    if let RowTail::Param(tp) = ask.tail {
                        acc.kinds.insert(tp, RowKind::Record);
                        acc.lacks
                            .entry(tp)
                            .or_insert_with(fx_index_set)
                            .extend(ask.fields.keys().copied());
                    }
                    for v in ask.fields.values().copied() {
                        self.collect_row_constraints_inner(v, true, fn_depth, acc);
                    }
                }
                if let Some(throw) = &effects.throw {
                    if let RowTail::Param(tp) = throw.tail {
                        acc.kinds.insert(tp, RowKind::Variant);
                        acc.lacks
                            .entry(tp)
                            .or_insert_with(fx_index_set)
                            .extend(throw.cases.keys().copied());
                    }
                    for v in throw.cases.values().flatten().copied() {
                        self.collect_row_constraints_inner(v, true, fn_depth, acc);
                    }
                }
                if let EffectTail::Param(tp) = effects.tail {
                    acc.eff_params.insert(tp);
                    if in_container || fn_depth >= 2 {
                        acc.container_eff_params.insert(tp);
                    }
                }
            }
            TyKind::Alias { def_id, args } => {
                if let Some(info) = self.state.tys.alias_defs.get(&def_id).cloned()
                    && acc.visited_aliases.insert(def_id)
                {
                    let expanded = self
                        .state
                        .tys
                        .substitute(info.target, &info.type_params, &args);
                    self.collect_row_constraints_inner(expanded, in_container, fn_depth, acc);
                    acc.visited_aliases.shift_remove(&def_id);
                } else {
                    self.collect_generic_arg_row_constraints(&args, fn_depth, acc);
                }
            }
            TyKind::Opaque { args, .. } | TyKind::Extern { args, .. } => {
                self.collect_generic_arg_row_constraints(&args, fn_depth, acc);
            }
            _ => {}
        }
    }

    fn collect_generic_arg_row_constraints(
        &mut self,
        args: &[GenericArg],
        fn_depth: u32,
        acc: &mut RowConstraintAcc<'_>,
    ) {
        for a in args {
            match a {
                GenericArg::Type(t) => {
                    self.collect_row_constraints_inner(*t, true, fn_depth, acc);
                }
                GenericArg::RecordRow(r) => {
                    if let RowTail::Param(tp) = r.tail {
                        acc.kinds.insert(tp, RowKind::Record);
                        acc.lacks
                            .entry(tp)
                            .or_insert_with(fx_index_set)
                            .extend(r.fields.keys().copied());
                    }
                    for v in r.fields.values().copied() {
                        self.collect_row_constraints_inner(v, true, fn_depth, acc);
                    }
                }
                GenericArg::VariantRow(v) => {
                    if let RowTail::Param(tp) = v.tail {
                        acc.kinds.insert(tp, RowKind::Variant);
                        acc.lacks
                            .entry(tp)
                            .or_insert_with(fx_index_set)
                            .extend(v.cases.keys().copied());
                    }
                    for p in v.cases.values().flatten().copied() {
                        self.collect_row_constraints_inner(p, true, fn_depth, acc);
                    }
                }
                GenericArg::RowTail(_) => {}
            }
        }
    }

    pub(crate) fn check_type_arg_count(
        &mut self,
        args: &[TypeArg],
        name: &str,
        expected: usize,
        span: Span,
    ) -> bool {
        if args.len() != expected {
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0301,
                    format!(
                        "`{name}` expects {expected} type argument(s), found {}",
                        args.len()
                    ),
                )
                .with_primary_label(span, "type argument count mismatch"),
            );
            false
        } else {
            true
        }
    }

    pub(crate) fn require_type_arg(
        &mut self,
        args: &[TypeArg],
        index: usize,
        name: &str,
        expected_count: usize,
        span: Span,
    ) -> TyId {
        match args.get(index) {
            Some(TypeArg::Type(t)) => self.lower_type_expr(*t),
            _ => {
                if args.len() == expected_count {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0301,
                            format!("`{name}` expects a type argument at position {}", index + 1),
                        )
                        .with_primary_label(span, "expected type argument"),
                    );
                }
                self.state.tys.error
            }
        }
    }

    fn lower_generic_args(
        &mut self,
        args: &[TypeArg],
        expected_params: &[TypeParamId],
        name: &str,
        span: Span,
    ) -> Vec<GenericArg> {
        self.check_type_arg_count(args, name, expected_params.len(), span);
        let mut out = Vec::with_capacity(expected_params.len());
        for (idx, &tp_id) in expected_params.iter().enumerate() {
            let tp_kind = self.resolved.type_params[tp_id.0 as usize].kind;
            match args.get(idx) {
                Some(TypeArg::Type(t)) => {
                    let lowered = self.lower_type_expr(*t);
                    if tp_kind == TypeParamKind::Row {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!(
                                    "`{name}` expects a row argument (`..R`) at position {}",
                                    idx + 1
                                ),
                            )
                            .with_primary_label(span, "expected row argument"),
                        );
                        out.push(GenericArg::RowTail(RowTail::Error));
                    } else {
                        out.push(GenericArg::Type(lowered));
                    }
                }
                Some(TypeArg::RowVar(row_use)) => {
                    let tail = self
                        .rf
                        .row_uses
                        .get(row_use)
                        .copied()
                        .map_or(RowTail::Error, RowTail::Param);
                    if tp_kind == TypeParamKind::Row {
                        out.push(GenericArg::RowTail(tail));
                    } else {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!(
                                    "`{name}` expects a type argument at position {}, found row variable",
                                    idx + 1
                                ),
                            )
                            .with_primary_label(span, "expected type argument"),
                        );
                        out.push(GenericArg::Type(self.state.tys.error));
                    }
                }
                None => {
                    if tp_kind == TypeParamKind::Row {
                        out.push(GenericArg::RowTail(RowTail::Error));
                    } else {
                        out.push(GenericArg::Type(self.state.tys.error));
                    }
                }
            }
        }
        out
    }

    fn lower_type_expr(&mut self, ty_id: TypeExprId) -> TyId {
        let span = self.hir.source_map.type_span(ty_id);
        match &self.hir.types[ty_id] {
            TypeExpr::Unit => self.state.tys.unit,
            TypeExpr::Error => self.state.tys.error,
            TypeExpr::Tuple(elems) => {
                let ts: Vec<TyId> = elems.iter().map(|&e| self.lower_type_expr(e)).collect();
                self.state.tys.alloc(TyKind::Tuple(ts))
            }
            TypeExpr::Record { fields, tail } => {
                let row_tail = if let Some(row_use) = tail {
                    self.rf
                        .row_uses
                        .get(row_use)
                        .copied()
                        .map_or(RowTail::Error, RowTail::Param)
                } else {
                    RowTail::Closed
                };
                let mut map = fx_index_map();
                for &(k, v) in fields {
                    let vty = self.lower_type_expr(v);
                    if map.insert(k, vty).is_some() {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "duplicate field `{}` in record type",
                                    self.interner.resolve(k)
                                ),
                            )
                            .with_primary_label(span, "duplicate record field"),
                        );
                    }
                }
                self.state
                    .tys
                    .alloc(TyKind::Record(RecordRow::open(map, row_tail)))
            }
            TypeExpr::Variant { cases, tail } => {
                let row_tail = if let Some(row_use) = tail {
                    self.rf
                        .row_uses
                        .get(row_use)
                        .copied()
                        .map_or(RowTail::Error, RowTail::Param)
                } else {
                    RowTail::Closed
                };
                let mut map = fx_index_map();
                for &(tag, payload) in cases {
                    let pty = payload.map(|p| self.lower_type_expr(p));
                    if map.insert(tag, pty).is_some() {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "duplicate variant tag `#{}` in variant type",
                                    self.interner.resolve(tag)
                                ),
                            )
                            .with_primary_label(span, "duplicate variant tag"),
                        );
                    }
                }
                self.state
                    .tys
                    .alloc(TyKind::Variant(VariantRow::open(map, row_tail)))
            }
            TypeExpr::Fn {
                is_async,
                params,
                ret,
                effects,
            } => {
                let ps: Vec<TyId> = params.iter().map(|&p| self.lower_type_expr(p)).collect();
                let r = self.lower_type_expr(*ret);
                let effs = self.lower_effects(effects, span);
                self.state.tys.alloc(TyKind::Fn {
                    is_async: *is_async,
                    params: ps,
                    ret: r,
                    effects: effs,
                })
            }
            TypeExpr::Path { args, .. } => {
                if let Some(&lid) = self.rf.type_local_candidates.get(&ty_id)
                    && let Some(&ComptimeValue::TypeVal(concrete)) =
                        self.comptime_env.locals.get(&lid)
                {
                    if !args.is_empty() {
                        let name = self
                            .interner
                            .resolve(self.rf.locals[lid.0 as usize].name)
                            .to_owned();
                        self.check_type_arg_count(args, &name, 0, span);
                    }
                    return concrete;
                }
                let res = self.rf.type_res.get(&ty_id).copied().unwrap_or(Res::Error);
                match res {
                    Res::TypeParam(tp_id) => {
                        if !args.is_empty() {
                            let name = self
                                .interner
                                .resolve(self.resolved.type_params[tp_id.0 as usize].name)
                                .to_owned();
                            self.check_type_arg_count(args, &name, 0, span);
                        }
                        if let Some(&concrete) = self.comptime_env.type_params.get(&tp_id) {
                            concrete
                        } else {
                            self.state.tys.alloc(TyKind::Param(tp_id))
                        }
                    }
                    Res::Local(lid) => {
                        if let Some(ComptimeValue::TypeVal(concrete)) =
                            self.comptime_env.locals.get(&lid)
                        {
                            *concrete
                        } else {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    "local variable is not a compile-time `type` value",
                                )
                                .with_primary_label(span, "expected compile-time type"),
                            );
                            self.state.tys.error
                        }
                    }
                    Res::Prim(PrimTy::Unit) => {
                        self.check_type_arg_count(args, "Unit", 0, span);
                        self.state.tys.unit
                    }
                    Res::Prim(PrimTy::Never) => {
                        self.check_type_arg_count(args, "Never", 0, span);
                        self.state.tys.never
                    }
                    Res::Prim(PrimTy::Bool) => {
                        self.check_type_arg_count(args, "Bool", 0, span);
                        self.state.tys.bool
                    }
                    Res::Prim(PrimTy::Int) => {
                        self.check_type_arg_count(args, "Int", 0, span);
                        self.state.tys.int
                    }
                    Res::Prim(PrimTy::Float) => {
                        self.check_type_arg_count(args, "Float", 0, span);
                        self.state.tys.float
                    }
                    Res::Prim(PrimTy::BigInt) => {
                        self.check_type_arg_count(args, "BigInt", 0, span);
                        self.state.tys.bigint
                    }
                    Res::Prim(PrimTy::String) => {
                        self.check_type_arg_count(args, "String", 0, span);
                        self.state.tys.string
                    }
                    Res::Prim(PrimTy::Array) => {
                        self.check_type_arg_count(args, "Array", 1, span);
                        let elem = self.require_type_arg(args, 0, "Array", 1, span);
                        self.state.tys.alloc(TyKind::Array(elem))
                    }
                    Res::Prim(PrimTy::Dict) => {
                        self.check_type_arg_count(args, "Dict", 2, span);
                        let k = self.require_type_arg(args, 0, "Dict", 2, span);
                        let v = self.require_type_arg(args, 1, "Dict", 2, span);
                        self.state.tys.alloc(TyKind::Dict(k, v))
                    }
                    Res::Prim(PrimTy::Option) => {
                        self.check_type_arg_count(args, "Option", 1, span);
                        let inner = self.require_type_arg(args, 0, "Option", 1, span);
                        self.state.tys.option_of(inner, self.interner)
                    }
                    Res::Prim(PrimTy::Result) => {
                        self.check_type_arg_count(args, "Result", 2, span);
                        let ok = self.require_type_arg(args, 0, "Result", 2, span);
                        let err = self.require_type_arg(args, 1, "Result", 2, span);
                        self.state.tys.result_of(ok, err, self.interner)
                    }
                    Res::Prim(PrimTy::Task) => {
                        self.check_type_arg_count(args, "Task", 2, span);
                        let ok = self.require_type_arg(args, 0, "Task", 2, span);
                        let err = self.require_type_arg(args, 1, "Task", 2, span);
                        self.state.tys.alloc(TyKind::Task { ok, err })
                    }
                    Res::Def(DefKind::TypeAlias, def_id) => {
                        if self.unguarded_bad.contains(&def_id) {
                            return self.state.tys.error;
                        }
                        let name = self.resolved.defs[def_id.0 as usize]
                            .name
                            .display(self.interner)
                            .into_owned();
                        let tp_ids = self
                            .resolved
                            .item_type_params
                            .get(&def_id)
                            .cloned()
                            .unwrap_or_default();
                        let gargs = self.lower_generic_args(args, &tp_ids, &name, span);

                        let is_rec = self.recursive_aliases.contains(&def_id)
                            || self
                                .state
                                .tys
                                .alias_defs
                                .get(&def_id)
                                .is_some_and(|i| i.is_recursive);
                        if is_rec {
                            self.state.tys.alloc(TyKind::Alias {
                                def_id,
                                args: gargs,
                            })
                        } else {
                            let target = if self.alias_exprs.contains_key(&def_id) {
                                self.resolve_alias_target(def_id)
                            } else {
                                self.state
                                    .tys
                                    .alias_defs
                                    .get(&def_id)
                                    .map_or(self.state.tys.error, |i| i.target)
                            };
                            self.state.tys.substitute(target, &tp_ids, &gargs)
                        }
                    }
                    Res::Def(DefKind::OpaqueType, def_id) => {
                        let name = self.resolved.defs[def_id.0 as usize]
                            .name
                            .display(self.interner)
                            .into_owned();
                        let tp_ids = self
                            .resolved
                            .item_type_params
                            .get(&def_id)
                            .cloned()
                            .unwrap_or_default();
                        let gargs = self.lower_generic_args(args, &tp_ids, &name, span);
                        self.state.tys.alloc(TyKind::Opaque {
                            def_id,
                            args: gargs,
                        })
                    }
                    Res::Def(DefKind::ExternType, def_id) => {
                        let name = self.resolved.defs[def_id.0 as usize]
                            .name
                            .display(self.interner)
                            .into_owned();
                        let tp_ids = self
                            .resolved
                            .item_type_params
                            .get(&def_id)
                            .cloned()
                            .unwrap_or_default();
                        let gargs = self.lower_generic_args(args, &tp_ids, &name, span);
                        self.state.tys.alloc(TyKind::Extern {
                            def_id,
                            args: gargs,
                        })
                    }
                    Res::StdType(StdBuiltinType::Unknown) => {
                        self.check_type_arg_count(args, "Unknown", 0, span);
                        self.state.tys.alloc(TyKind::Unknown)
                    }
                    Res::StdType(StdBuiltinType::JsonValue) => {
                        self.check_type_arg_count(args, "Json::Value", 0, span);
                        self.state.tys.json_value_ty(self.interner)
                    }
                    Res::Error => self.state.tys.error,
                    _ => self.state.tys.error,
                }
            }
        }
    }

    fn expand_head(&mut self, ty: TyId) -> TyId {
        crate::ty::HeadExpander::transparent(&self.transparent_scopes).expand(
            &mut self.state.tys,
            &self.unify,
            ty,
        )
    }

    pub(crate) fn unify(&mut self, expected: TyId, actual: TyId, span: Span) {
        let ctx = UnifyCtx {
            interner: self.interner,
            transparent_scopes: &self.transparent_scopes,
            param_lacks: &self.current_param_lacks,
        };
        self.unify.unify(
            &mut self.state.tys,
            ctx,
            expected,
            actual,
            span,
            &mut self.state.diagnostics,
        );
    }

    fn unify_in_container(&mut self, expected: TyId, actual: TyId, span: Span) {
        self.unify.enter_container_depth();
        self.unify(expected, actual, span);
        self.unify.exit_container_depth();
    }

    pub(crate) fn instantiate_fn(
        &mut self,
        def_id: DefId,
        call_expr: Option<(ExprId, &[TypeArg])>,
        span: Span,
    ) -> TyId {
        self.instantiate_fn_inner(def_id, call_expr, false, span)
    }

    fn instantiate_fn_value(&mut self, def_id: DefId, span: Span) -> TyId {
        self.instantiate_fn_inner(def_id, None, true, span)
    }

    fn instantiate_fn_inner(
        &mut self,
        def_id: DefId,
        call_expr: Option<(ExprId, &[TypeArg])>,
        pin_all_effects: bool,
        span: Span,
    ) -> TyId {
        let Some(scheme) = self.state.fn_schemes.get(&def_id).cloned() else {
            return self
                .state
                .def_tys
                .get(&def_id)
                .copied()
                .unwrap_or(self.state.tys.error);
        };
        if scheme.type_params.is_empty() {
            if let Some((_, targs)) = call_expr
                && !targs.is_empty()
            {
                let name = self.resolved.defs[def_id.0 as usize]
                    .name
                    .display(self.interner)
                    .into_owned();
                self.check_type_arg_count(targs, &name, 0, span);
            }
            return scheme.ty;
        }

        let mut ty_map: FxIndexMap<TypeParamId, TyId> = fx_index_map();
        let mut rec_map: FxIndexMap<TypeParamId, RecordRow> = fx_index_map();
        let mut var_map: FxIndexMap<TypeParamId, VariantRow> = fx_index_map();
        let mut eff_map: FxIndexMap<TypeParamId, EffectRow> = fx_index_map();

        let explicit = call_expr.filter(|(_, targs)| !targs.is_empty());
        if let Some((_, targs)) = explicit {
            let name = self.resolved.defs[def_id.0 as usize]
                .name
                .display(self.interner)
                .into_owned();
            self.check_type_arg_count(targs, &name, scheme.type_params.len(), span);
            for (idx, &tp) in scheme.type_params.iter().enumerate() {
                let kind = self.resolved.type_params[tp.0 as usize].kind;
                match targs.get(idx) {
                    Some(TypeArg::Type(t)) => {
                        let lowered = self.lower_type_expr(*t);
                        if kind == TypeParamKind::Row {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    format!(
                                        "`{name}` expects a row argument (`..R`) at position {}",
                                        idx + 1
                                    ),
                                )
                                .with_primary_label(span, "expected row argument"),
                            );
                            rec_map.insert(tp, RecordRow::open(fx_index_map(), RowTail::Error));
                            var_map.insert(tp, VariantRow::open(fx_index_map(), RowTail::Error));
                            eff_map.insert(tp, EffectRow::new(None, None, EffectTail::Error));
                        } else {
                            ty_map.insert(tp, lowered);
                        }
                    }
                    Some(TypeArg::RowVar(row_use)) => {
                        if kind != TypeParamKind::Row {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    format!(
                                        "`{name}` expects a type argument at position {}, found row variable",
                                        idx + 1
                                    ),
                                )
                                .with_primary_label(span, "expected type argument"),
                            );
                            ty_map.insert(tp, self.state.tys.error);
                        } else {
                            let arg_tp = self.rf.row_uses.get(row_use).copied();
                            if let Some(arg_tp_id) = arg_tp
                                && let Some(req_lacks) = scheme.param_lacks.get(&tp)
                            {
                                let guaranteed = self.current_param_lacks.get(&arg_tp_id);
                                for &sym in req_lacks {
                                    if !guaranteed.is_some_and(|s| s.contains(&sym)) {
                                        self.state.diagnostics.push(
                                            Diagnostic::error(
                                                ErrorCode::E0311,
                                                format!(
                                                    "row argument is not guaranteed to lack label `{}` required by `{name}`",
                                                    self.interner.resolve(sym)
                                                ),
                                            )
                                            .with_primary_label(span, "missing lacks constraint"),
                                        );
                                    }
                                }
                            }
                            let tail = arg_tp.map_or(RowTail::Error, RowTail::Param);
                            rec_map.insert(tp, RecordRow::open(fx_index_map(), tail));
                            var_map.insert(tp, VariantRow::open(fx_index_map(), tail));
                            let eff_tail = arg_tp.map_or(EffectTail::Error, EffectTail::Param);
                            eff_map.insert(tp, EffectRow::new(None, None, eff_tail));
                        }
                    }
                    None => {
                        if kind == TypeParamKind::Row {
                            let rk = scheme
                                .row_kinds
                                .get(&tp)
                                .copied()
                                .unwrap_or(RowKind::Record);
                            let lacks = scheme
                                .param_lacks
                                .get(&tp)
                                .cloned()
                                .unwrap_or_else(fx_index_set);
                            let rv = self.unify.fresh_row_var(rk, lacks);
                            rec_map.insert(tp, RecordRow::open(fx_index_map(), RowTail::Infer(rv)));
                            var_map
                                .insert(tp, VariantRow::open(fx_index_map(), RowTail::Infer(rv)));
                            if scheme.effect_params.contains(&tp) {
                                let ev = if pin_all_effects
                                    || scheme.container_effect_params.contains(&tp)
                                {
                                    self.unify.fresh_eff_var_pinned_with_ctx()
                                } else {
                                    self.unify.fresh_eff_var()
                                };
                                if scheme.row_kinds.get(&tp) == Some(&RowKind::Variant) {
                                    self.unify.link_eff_var_throw_row(ev, rv);
                                }
                                eff_map
                                    .insert(tp, EffectRow::new(None, None, EffectTail::Infer(ev)));
                            }
                        } else {
                            let fv = self.unify.fresh_var(&mut self.state.tys);
                            ty_map.insert(tp, fv);
                        }
                    }
                }
            }
        } else {
            for &tp in &scheme.type_params {
                let kind = self.resolved.type_params[tp.0 as usize].kind;
                if kind == TypeParamKind::Row {
                    let rk = scheme
                        .row_kinds
                        .get(&tp)
                        .copied()
                        .unwrap_or(RowKind::Record);
                    let lacks = scheme
                        .param_lacks
                        .get(&tp)
                        .cloned()
                        .unwrap_or_else(fx_index_set);
                    let rv = self.unify.fresh_row_var(rk, lacks);
                    rec_map.insert(tp, RecordRow::open(fx_index_map(), RowTail::Infer(rv)));
                    var_map.insert(tp, VariantRow::open(fx_index_map(), RowTail::Infer(rv)));
                    if scheme.effect_params.contains(&tp) {
                        let ev = if pin_all_effects || scheme.container_effect_params.contains(&tp)
                        {
                            self.unify.fresh_eff_var_pinned_with_ctx()
                        } else {
                            self.unify.fresh_eff_var()
                        };
                        if scheme.row_kinds.get(&tp) == Some(&RowKind::Variant) {
                            self.unify.link_eff_var_throw_row(ev, rv);
                        }
                        eff_map.insert(tp, EffectRow::new(None, None, EffectTail::Infer(ev)));
                    }
                } else {
                    let fv = self.unify.fresh_var(&mut self.state.tys);
                    ty_map.insert(tp, fv);
                }
            }
        }

        self.state
            .tys
            .substitute_maps(scheme.ty, &ty_map, &rec_map, &var_map, &eff_map)
    }

    /// Pre-pass checking all `comptime fn` definitions statically before any `const` or runtime
    /// item can invoke CTFE. Ensures 1-field shorthand `{ x }` records inside `comptime fn` bodies
    /// are recorded in `state.shorthand_record_exprs` regardless of item declaration order.
    fn check_comptime_fn_defs(&mut self, items: &[ItemId]) {
        for &item_id in items {
            let item = &self.hir.items[item_id];
            match &item.kind {
                ItemKind::Mod(m) => {
                    self.check_comptime_fn_defs(&m.items);
                }
                ItemKind::Fn(f) if f.kind == FnKind::Comptime => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        self.ensure_same_file_def_checked(def_id, item_id);
                    }
                }
                _ => {}
            }
        }
    }

    fn collect_expr_def_refs(
        hir: &ModuleHir,
        rf: &ResolvedFile,
        expr_id: ExprId,
        out: &mut Vec<DefId>,
    ) {
        match &hir.exprs[expr_id] {
            Expr::Path(_) => {
                if let Some(&Res::Def(DefKind::Const | DefKind::Fn, def_id)) =
                    rf.expr_res.get(&expr_id)
                {
                    out.push(def_id);
                }
            }
            Expr::Variant {
                payload: Some(p), ..
            } => Self::collect_expr_def_refs(hir, rf, *p, out),
            Expr::Record { spread, fields } => {
                if let Some(s) = spread {
                    Self::collect_expr_def_refs(hir, rf, *s, out);
                }
                for &(_, fe) in fields {
                    Self::collect_expr_def_refs(hir, rf, fe, out);
                }
            }
            Expr::Array(xs) | Expr::Tuple(xs) => {
                for &x in xs {
                    Self::collect_expr_def_refs(hir, rf, x, out);
                }
            }
            Expr::Unary { expr, .. }
            | Expr::Field { base: expr, .. }
            | Expr::Throw(expr)
            | Expr::Closure { body: expr, .. } => {
                Self::collect_expr_def_refs(hir, rf, *expr, out);
            }
            Expr::Binary { lhs, rhs, .. }
            | Expr::Provide {
                env: lhs,
                body: rhs,
            } => {
                Self::collect_expr_def_refs(hir, rf, *lhs, out);
                Self::collect_expr_def_refs(hir, rf, *rhs, out);
            }
            Expr::Call { callee, args, .. } => {
                Self::collect_expr_def_refs(hir, rf, *callee, out);
                for &a in args {
                    Self::collect_expr_def_refs(hir, rf, a, out);
                }
            }
            Expr::Block { stmts, tail } => {
                for &sid in stmts {
                    Self::collect_stmt_def_refs(hir, rf, sid, out);
                }
                if let Some(t) = tail {
                    Self::collect_expr_def_refs(hir, rf, *t, out);
                }
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                Self::collect_expr_def_refs(hir, rf, *cond, out);
                Self::collect_expr_def_refs(hir, rf, *then_branch, out);
                if let Some(e) = else_branch {
                    Self::collect_expr_def_refs(hir, rf, *e, out);
                }
            }
            Expr::Match { scrutinee, arms } => {
                Self::collect_expr_def_refs(hir, rf, *scrutinee, out);
                for arm in arms {
                    if let Some(g) = arm.guard {
                        Self::collect_expr_def_refs(hir, rf, g, out);
                    }
                    Self::collect_expr_def_refs(hir, rf, arm.body, out);
                }
            }
            Expr::Try { body, arms, .. } => {
                Self::collect_expr_def_refs(hir, rf, *body, out);
                for arm in arms {
                    if let Some(g) = arm.guard {
                        Self::collect_expr_def_refs(hir, rf, g, out);
                    }
                    Self::collect_expr_def_refs(hir, rf, arm.body, out);
                }
            }
            Expr::Literal(_)
            | Expr::Variant { payload: None, .. }
            | Expr::PerformAsk
            | Expr::Missing => {}
        }
    }

    fn collect_stmt_def_refs(
        hir: &ModuleHir,
        rf: &ResolvedFile,
        stmt_id: StmtId,
        out: &mut Vec<DefId>,
    ) {
        match &hir.stmts[stmt_id] {
            Stmt::Let { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::Return(Some(value))
            | Stmt::Throw(value)
            | Stmt::Expr(value) => {
                Self::collect_expr_def_refs(hir, rf, *value, out);
            }
            Stmt::Const(c) => {
                Self::collect_expr_def_refs(hir, rf, c.value, out);
            }
            Stmt::For { iter, body, .. } | Stmt::While { cond: iter, body } => {
                Self::collect_expr_def_refs(hir, rf, *iter, out);
                Self::collect_expr_def_refs(hir, rf, *body, out);
            }
            Stmt::Return(None) | Stmt::Break | Stmt::Continue => {}
        }
    }

    /// Ensure every same-file `const` and `fn` transitively reachable from `expr_id` has been
    /// statically type-checked (populating `shorthand_record_exprs` and memoizing its TIR)
    /// before CTFE evaluates `expr_id`.
    fn ensure_ctfe_deps_checked_for_expr(&mut self, expr_id: ExprId) {
        let mut initial_refs = Vec::new();
        Self::collect_expr_def_refs(self.hir, self.rf, expr_id, &mut initial_refs);
        let mut visited = fx_index_set();
        for def_id in initial_refs {
            self.ensure_ctfe_dep_dfs(def_id, &mut visited);
        }
    }

    /// Ensure `root_def` and every same-file `const` / `fn` it transitively references have been
    /// statically type-checked before CTFE evaluates `root_def`.
    fn ensure_ctfe_deps_checked_for_def(&mut self, root_def: DefId) {
        let mut visited = fx_index_set();
        self.ensure_ctfe_dep_dfs(root_def, &mut visited);
    }

    fn ensure_ctfe_dep_dfs(&mut self, def_id: DefId, visited: &mut FxIndexSet<DefId>) {
        if !visited.insert(def_id) {
            return;
        }
        let Some(&item_id) = self.same_file_item_by_def.get(&def_id) else {
            return;
        };
        if self.state.comptime_type_fns.contains_key(&def_id) {
            return;
        }
        let Some(&out_hir) = self.hirs.get(&self.output_file) else {
            return;
        };
        let Some(out_rf) = self.resolved.files.get(&self.output_file) else {
            return;
        };
        let body_expr = match &out_hir.items[item_id].kind {
            ItemKind::Const(c) => Some(c.value),
            ItemKind::Fn(f) => Some(f.body),
            _ => None,
        };
        if let Some(body_id) = body_expr {
            let mut child_refs = Vec::new();
            Self::collect_expr_def_refs(out_hir, out_rf, body_id, &mut child_refs);
            for child in child_refs {
                self.ensure_ctfe_dep_dfs(child, visited);
            }
        }
        self.ensure_same_file_def_checked(def_id, item_id);
    }

    fn ensure_same_file_def_checked(&mut self, def_id: DefId, item_id: ItemId) {
        if self.checked_defs.contains(&def_id) || self.checking_defs.contains(&def_id) {
            return;
        }
        if self.state.comptime_type_fns.contains_key(&def_id) {
            return;
        }
        let Some(&out_hir) = self.hirs.get(&self.output_file) else {
            return;
        };
        let Some(out_rf) = self.resolved.files.get(&self.output_file) else {
            return;
        };

        self.checking_defs.insert(def_id);

        let prev_hir = self.hir;
        let prev_rf = self.rf;
        let def_scopes = self.collect_ancestor_scopes(def_id);
        let prev_scopes = std::mem::replace(&mut self.transparent_scopes, def_scopes);
        let prev_local_tys = std::mem::take(&mut self.local_tys);
        let prev_local_fn_abis = std::mem::take(&mut self.local_fn_abis);
        let prev_lacks = std::mem::take(&mut self.current_param_lacks);
        let prev_ret = self.current_ret_ty.take();
        let prev_loop = std::mem::replace(&mut self.loop_depth, 0);
        let prev_ambient = std::mem::replace(&mut self.ambient, AmbientEffects::new(false, false));
        let prev_comptime_env = std::mem::replace(&mut self.comptime_env, ComptimeEnv::new());
        let prev_in_comptime = std::mem::replace(&mut self.in_comptime_fn_def, false);
        let prev_struct_body = self.structural_body_expr.take();
        let prev_dict_checks = std::mem::take(&mut self.pending_dict_key_checks);

        self.hir = out_hir;
        self.rf = out_rf;

        let item = &out_hir.items[item_id];
        match &item.kind {
            ItemKind::Const(c) => {
                let tir_const = self.check_const_item(item_id, def_id, c, item.visibility);
                self.prechecked_consts.insert(def_id, tir_const);
            }
            ItemKind::Fn(f) => {
                if let Some(fn_name_sym) = self.resolved.defs[def_id.0 as usize].name.symbol() {
                    let (abi, params, ret_ty, body) = self.check_fn_body_item(item_id, def_id, f);
                    if f.kind == FnKind::Comptime {
                        self.comptime_tir_fns.push(TirFn {
                            def_id,
                            name: fn_name_sym,
                            visibility: item.visibility,
                            is_async: false,
                            abi,
                            params,
                            ret_ty,
                            body,
                            transparent_scopes: self.transparent_scopes.iter().copied().collect(),
                        });
                    } else {
                        self.prechecked_fns.insert(
                            def_id,
                            TirFn {
                                def_id,
                                name: fn_name_sym,
                                visibility: item.visibility,
                                is_async: f.kind == FnKind::Async,
                                abi,
                                params,
                                ret_ty,
                                body,
                                transparent_scopes: Vec::new(),
                            },
                        );
                    }
                }
            }
            _ => {}
        }

        let new_locals = std::mem::replace(&mut self.local_tys, prev_local_tys);
        for (lid, lty) in new_locals {
            self.local_tys.entry(lid).or_insert(lty);
        }
        self.local_fn_abis = prev_local_fn_abis;
        self.current_param_lacks = prev_lacks;
        self.current_ret_ty = prev_ret;
        self.loop_depth = prev_loop;
        self.ambient = prev_ambient;
        self.comptime_env = prev_comptime_env;
        self.in_comptime_fn_def = prev_in_comptime;
        self.structural_body_expr = prev_struct_body;
        self.pending_dict_key_checks = prev_dict_checks;
        self.transparent_scopes = prev_scopes;
        self.hir = prev_hir;
        self.rf = prev_rf;

        self.checking_defs.shift_remove(&def_id);
        self.checked_defs.insert(def_id);
    }

    fn check_const_item(
        &mut self,
        item_id: ItemId,
        def_id: DefId,
        c: &ConstDecl,
        visibility: Visibility,
    ) -> TirConst {
        let const_span = self.hir.source_map.item_span(item_id);
        let ty = self
            .state
            .def_tys
            .get(&def_id)
            .copied()
            .unwrap_or(self.state.tys.error);
        let prev_ambient = std::mem::replace(&mut self.ambient, AmbientEffects::new(false, false));
        let prev_in_comptime = std::mem::replace(&mut self.in_comptime_fn_def, false);
        let prev_struct_body = self.structural_body_expr.take();
        let prev_dict_checks = std::mem::take(&mut self.pending_dict_key_checks);
        let mut value = self.check_expr(c.value, ty);
        self.structural_body_expr = prev_struct_body;
        self.in_comptime_fn_def = prev_in_comptime;
        let _ = self.flush_ask_captures(true);
        self.flush_throw_captures(true);
        self.flush_dict_key_checks();
        self.pending_dict_key_checks = prev_dict_checks;
        let const_ambient = std::mem::replace(&mut self.ambient, prev_ambient);
        let name_sym = self.resolved.defs[def_id.0 as usize]
            .name
            .symbol()
            .unwrap_or_else(|| self.interner.intern("_"));
        let cname = self.interner.resolve(name_sym).to_owned();
        self.verify_fn_effects(
            &const_ambient,
            &EffectRow::pure(),
            &cname,
            const_span,
            false,
            false,
        );
        self.normalize_tir_expr(&mut value);
        TirConst {
            def_id,
            name: name_sym,
            visibility,
            ty,
            value,
        }
    }

    fn check_fn_body_item(
        &mut self,
        item_id: ItemId,
        def_id: DefId,
        f: &FnDecl,
    ) -> (EffectAbi, Vec<(LocalId, Symbol, TyId)>, TyId, TirExpr) {
        let fn_span = self.hir.source_map.item_span(item_id);
        let fn_ty = self
            .state
            .def_tys
            .get(&def_id)
            .copied()
            .unwrap_or(self.state.tys.error);
        let (param_tys, ret_ty, decl_effects) = match self.state.tys.get(fn_ty).clone() {
            TyKind::Fn {
                params,
                ret,
                effects,
                ..
            } => (params, ret, effects),
            _ => (Vec::new(), self.state.tys.error, EffectRow::pure()),
        };
        let abi = self
            .state
            .fn_schemes
            .get(&def_id)
            .map_or_else(|| decl_effects.abi(), |s| s.runtime_abi.abi);
        let mut params = Vec::new();
        for (idx, (p, &pty)) in f.sig.params.iter().zip(&param_tys).enumerate() {
            if let Some(&lid) = self.rf.param_locals.get(&(item_id, idx))
                && let Some(pname) = p.name
            {
                self.local_tys.insert(lid, pty);
                if let Some(p_rabi) = self.fn_abi_from_ty(pty) {
                    self.local_fn_abis.insert(lid, p_rabi);
                }
                params.push((lid, pname, pty));
            }
        }
        let prev_lacks = std::mem::replace(
            &mut self.current_param_lacks,
            self.state
                .fn_schemes
                .get(&def_id)
                .map(|s| s.param_lacks.clone())
                .unwrap_or_else(fx_index_map),
        );
        let prev_ret = self.current_ret_ty.replace(ret_ty);
        let prev_loop = std::mem::replace(&mut self.loop_depth, 0);
        let prev_in_comptime =
            std::mem::replace(&mut self.in_comptime_fn_def, f.kind == FnKind::Comptime);
        let mut fn_init_ambient =
            AmbientEffects::new(f.kind == FnKind::Async, abi == EffectAbi::WithCtx);
        if let Some(ask_row) = &decl_effects.ask {
            fn_init_ambient.known_ask_fields = self.unify.normalize_record_row(ask_row).fields;
        }
        let prev_ambient = std::mem::replace(&mut self.ambient, fn_init_ambient);
        let prev_struct_body = self.structural_body_expr.replace(f.body);
        let prev_dict_checks = std::mem::take(&mut self.pending_dict_key_checks);
        let mut body = self.check_expr(f.body, ret_ty);
        self.structural_body_expr = prev_struct_body;
        let _ = self.flush_ask_captures(true);
        self.flush_throw_captures(true);
        self.flush_dict_key_checks();
        self.pending_dict_key_checks = prev_dict_checks;
        let fn_ambient = std::mem::replace(&mut self.ambient, prev_ambient);
        self.in_comptime_fn_def = prev_in_comptime;
        let def_info = &self.resolved.defs[def_id.0 as usize];
        let fn_name = def_info.name.display(self.interner).into_owned();
        let is_entrypoint_main = matches!(def_info.owner, ScopeOwner::File(_))
            && def_info.visibility == Visibility::Public
            && matches!(f.kind, FnKind::Normal | FnKind::Async)
            && fn_name == "main";
        self.verify_fn_effects(
            &fn_ambient,
            &decl_effects,
            &fn_name,
            fn_span,
            true,
            is_entrypoint_main,
        );
        self.normalize_tir_expr(&mut body);
        self.loop_depth = prev_loop;
        self.current_ret_ty = prev_ret;
        self.current_param_lacks = prev_lacks;
        (abi, params, ret_ty, body)
    }

    fn check_items(&mut self, items: &[ItemId]) -> Vec<TirItem> {
        let mut out = Vec::new();
        for &item_id in items {
            let item = &self.hir.items[item_id];
            match &item.kind {
                ItemKind::Mod(m) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        self.transparent_scopes
                            .insert(ScopeOwner::InlineMod(def_id));
                        let sub = self.check_items(&m.items);
                        self.transparent_scopes
                            .shift_remove(&ScopeOwner::InlineMod(def_id));
                        if let Some(name) = self.resolved.defs[def_id.0 as usize].name.symbol() {
                            out.push(TirItem::Mod(TirMod {
                                def_id,
                                name,
                                visibility: item.visibility,
                                items: sub,
                            }));
                        }
                    }
                }
                ItemKind::Const(c) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        if let Some(tir_const) = self.prechecked_consts.shift_remove(&def_id) {
                            out.push(TirItem::Const(tir_const));
                        } else {
                            self.checking_defs.insert(def_id);
                            let tir_const =
                                self.check_const_item(item_id, def_id, c, item.visibility);
                            self.checking_defs.shift_remove(&def_id);
                            self.checked_defs.insert(def_id);
                            out.push(TirItem::Const(tir_const));
                        }
                    }
                }
                ItemKind::Fn(f) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        // `fn<comptime T: type>` is type-checked and emitted on demand per specialization.
                        // `comptime fn` was already statically checked in `check_comptime_fn_defs` and is erased from JS.
                        if f.kind == FnKind::Comptime
                            || self.state.comptime_type_fns.contains_key(&def_id)
                        {
                            continue;
                        }
                        if let Some(tir_fn) = self.prechecked_fns.shift_remove(&def_id) {
                            out.push(TirItem::Fn(tir_fn));
                        } else {
                            self.checking_defs.insert(def_id);
                            let (abi, params, ret_ty, body) =
                                self.check_fn_body_item(item_id, def_id, f);
                            self.checking_defs.shift_remove(&def_id);
                            self.checked_defs.insert(def_id);
                            if let Some(name) = self.resolved.defs[def_id.0 as usize].name.symbol()
                            {
                                out.push(TirItem::Fn(TirFn {
                                    def_id,
                                    name,
                                    visibility: item.visibility,
                                    is_async: f.kind == FnKind::Async,
                                    abi,
                                    params,
                                    ret_ty,
                                    body,
                                    transparent_scopes: Vec::new(),
                                }));
                            }
                        }
                    }
                }
                ItemKind::ExternBlock(eb) => {
                    let js_err_sym = self.interner.intern("JsError");
                    let mut fns = Vec::with_capacity(eb.fns.len());
                    for (idx, ef) in eb.fns.iter().enumerate() {
                        if let Some(&def_id) = self.rf.extern_fn_defs.get(&(item_id, idx)) {
                            let abi = self
                                .state
                                .fn_schemes
                                .get(&def_id)
                                .map_or(EffectAbi::Pure, |s| s.runtime_abi.abi);
                            let mut param_callbacks = vec![None; ef.sig.params.len()];
                            let mut wraps_js_error = false;
                            let mut throw_pass_through =
                                ExternThrowPassThrough::DeclaredTags(Vec::new());
                            let mut returns_task = false;
                            let mut task_wraps_js_error = false;
                            let mut task_throw_pass_through =
                                ExternThrowPassThrough::DeclaredTags(Vec::new());

                            if let Some(&fty) = self.state.def_tys.get(&def_id)
                                && let TyKind::Fn {
                                    params: fn_params,
                                    ret: fn_ret,
                                    effects,
                                    ..
                                } = self.state.tys.get(fty).clone()
                            {
                                for (p_idx, &pty) in fn_params.iter().enumerate() {
                                    let p_head = self.expand_head(pty);
                                    if let TyKind::Fn {
                                        is_async: cb_async,
                                        params: cb_params,
                                        effects: cb_eff,
                                        ..
                                    } = self.state.tys.get(p_head).clone()
                                    {
                                        let cb_abi = self.unify.effect_row_abi(&cb_eff);
                                        if (cb_async || cb_abi == EffectAbi::WithCtx)
                                            && p_idx < param_callbacks.len()
                                        {
                                            param_callbacks[p_idx] = Some(ExternCallbackParam {
                                                is_async: cb_async,
                                                abi: cb_abi,
                                                param_count: cb_params.len(),
                                            });
                                        }
                                    }
                                }
                                let norm = self.unify.normalize_effect_row(&effects);
                                let eff_open = matches!(norm.tail, EffectTail::Param(_));
                                if let Some(v) = &norm.throw {
                                    let flat = self.unify.normalize_variant_row(v);
                                    wraps_js_error = flat.cases.contains_key(&js_err_sym);
                                    throw_pass_through = if eff_open || flat.tail != RowTail::Closed
                                    {
                                        ExternThrowPassThrough::AnyYuzuThrow
                                    } else {
                                        ExternThrowPassThrough::DeclaredTags(
                                            flat.cases.keys().copied().collect(),
                                        )
                                    };
                                } else if eff_open {
                                    throw_pass_through = ExternThrowPassThrough::AnyYuzuThrow;
                                }
                                if !ef.is_async {
                                    let ret_head = self.expand_head(fn_ret);
                                    if let TyKind::Task { err, .. } =
                                        self.state.tys.get(ret_head).clone()
                                    {
                                        returns_task = true;
                                        let err_head = self.expand_head(err);
                                        match self.state.tys.get(err_head).clone() {
                                            TyKind::Variant(v) => {
                                                let flat = self.unify.normalize_variant_row(&v);
                                                task_wraps_js_error =
                                                    flat.cases.contains_key(&js_err_sym);
                                                task_throw_pass_through =
                                                    if flat.tail != RowTail::Closed {
                                                        ExternThrowPassThrough::AnyYuzuThrow
                                                    } else {
                                                        ExternThrowPassThrough::DeclaredTags(
                                                            flat.cases.keys().copied().collect(),
                                                        )
                                                    };
                                            }
                                            TyKind::Param(_) => {
                                                task_throw_pass_through =
                                                    ExternThrowPassThrough::AnyYuzuThrow;
                                            }
                                            _ => {}
                                        }
                                    }
                                }
                            }
                            if let Some(name) = self.resolved.defs[def_id.0 as usize].name.symbol()
                            {
                                fns.push(TirExternFn {
                                    def_id,
                                    name,
                                    visibility: ef.visibility,
                                    is_async: ef.is_async,
                                    abi,
                                    param_count: ef.sig.params.len(),
                                    param_callbacks,
                                    wraps_js_error,
                                    throw_pass_through,
                                    returns_task,
                                    task_wraps_js_error,
                                    task_throw_pass_through,
                                });
                            }
                        }
                    }
                    out.push(TirItem::ExternBlock(TirExternBlock {
                        from: eb.from.clone(),
                        fns,
                    }));
                }
                _ => {}
            }
        }
        out
    }

    fn flush_ask_captures(&mut self, close_tails: bool) -> Vec<(RowVarId, Span)> {
        self.resolve_known_ask_captures();
        let captures = std::mem::take(&mut self.ambient.ask_capture_vars);
        let mut still_open = Vec::new();
        for (rv, span) in captures {
            let flat = self
                .unify
                .normalize_record_row(&RecordRow::open(fx_index_map(), RowTail::Infer(rv)));
            for (field, fty) in flat.fields {
                self.record_ask_field(field, fty, span);
            }
            match flat.tail {
                RowTail::Param(tp) => {
                    self.ambient.ask_open_tails.push((RowTail::Param(tp), span));
                }
                RowTail::Infer(rem_rv) => {
                    if close_tails {
                        self.unify.close_record_row_var(rem_rv);
                    } else {
                        still_open.push((rem_rv, span));
                    }
                }
                RowTail::Closed | RowTail::Error => {}
            }
        }
        still_open
    }

    fn resolve_known_ask_captures(&mut self) {
        if self.ambient.ask_capture_vars.is_empty() || self.ambient.known_ask_fields.is_empty() {
            return;
        }
        let captures = self.ambient.ask_capture_vars.clone();
        for (rv, span) in captures {
            let flat = self
                .unify
                .normalize_record_row(&RecordRow::open(fx_index_map(), RowTail::Infer(rv)));
            for (field, fty) in flat.fields {
                if let Some(&known_ty) = self.ambient.known_ask_fields.get(&field) {
                    self.unify_in_container(fty, known_ty, span);
                }
            }
        }
    }

    fn flush_throw_captures(&mut self, close_tails: bool) {
        let captures = std::mem::take(&mut self.ambient.throw_capture_vars);
        for (rv, span) in captures {
            let flat = self
                .unify
                .normalize_variant_row(&VariantRow::open(fx_index_map(), RowTail::Infer(rv)));
            for (tag, payload) in flat.cases {
                self.record_throw_case(tag, payload, span);
            }
            match flat.tail {
                RowTail::Param(tp) => {
                    self.ambient
                        .throw_open_tails
                        .push((RowTail::Param(tp), span));
                }
                RowTail::Infer(rem_rv) => {
                    if close_tails {
                        self.unify.close_variant_row_var(rem_rv);
                    } else {
                        self.ambient.throw_capture_vars.push((rem_rv, span));
                    }
                }
                RowTail::Closed | RowTail::Error => {}
            }
        }
    }

    fn record_ask_field(&mut self, field: Symbol, ty: TyId, span: Span) {
        if let Some(&(prev_ty, _)) = self.ambient.ask_fields.get(&field) {
            self.unify_in_container(prev_ty, ty, span);
        } else {
            self.ambient.ask_fields.insert(field, (ty, span));
        }
    }

    fn record_throw_case(&mut self, tag: Symbol, payload: Option<TyId>, span: Span) {
        if let Some(&(prev_payload, _)) = self.ambient.throw_cases.get(&tag) {
            match (prev_payload, payload) {
                (Some(t1), Some(t2)) => self.unify_in_container(t1, t2, span),
                (None, None) => {}
                _ => {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0312,
                            format!(
                                "variant tag `#{}` thrown with inconsistent payload",
                                self.interner.resolve(tag)
                            ),
                        )
                        .with_primary_label(span, "payload mismatch"),
                    );
                }
            }
        } else {
            self.ambient.throw_cases.insert(tag, (payload, span));
        }
    }

    fn merge_throw_ty(&mut self, ty: TyId, span: Span, track_infer_tail: bool) {
        let head = self.expand_head(ty);
        match self.state.tys.get(head).clone() {
            TyKind::Never | TyKind::Error => {}
            TyKind::Variant(row) => {
                let flat = self.unify.normalize_variant_row(&row);
                for (tag, payload) in flat.cases {
                    self.record_throw_case(tag, payload, span);
                }
                match flat.tail {
                    RowTail::Param(tp) => {
                        self.ambient
                            .throw_open_tails
                            .push((RowTail::Param(tp), span));
                    }
                    RowTail::Infer(rv) if track_infer_tail => {
                        self.ambient.throw_capture_vars.push((rv, span));
                    }
                    _ => {}
                }
            }
            TyKind::Infer(_) => {
                let rv = self.unify.fresh_row_var(RowKind::Variant, fx_index_set());
                let open_var = self.state.tys.alloc(TyKind::Variant(VariantRow::open(
                    fx_index_map(),
                    RowTail::Infer(rv),
                )));
                self.unify(open_var, head, span);
                self.ambient.throw_capture_vars.push((rv, span));
            }
            TyKind::Param(tp) => {
                self.ambient.throw_ty_params.push((tp, span));
            }
            _ => {}
        }
    }

    pub(crate) fn merge_effect_row_into_ambient(
        &mut self,
        eff: &EffectRow,
        merge_ask: bool,
        merge_throw: bool,
        span: Span,
    ) {
        let flat = self.normalize_and_validate_effect_row(eff, span);
        if merge_ask && let Some(ask_row) = &flat.ask {
            self.ambient.performed_ask_span.get_or_insert(span);
            let rec = self.unify.normalize_record_row(ask_row);
            for (k, v) in rec.fields {
                self.record_ask_field(k, v, span);
            }
            match rec.tail {
                RowTail::Param(tp) => {
                    self.ambient.ask_open_tails.push((RowTail::Param(tp), span));
                }
                RowTail::Infer(rv) => {
                    self.ambient.ask_capture_vars.push((rv, span));
                }
                RowTail::Closed | RowTail::Error => {}
            }
        }
        if merge_throw && let Some(throw_row) = &flat.throw {
            let var = self.unify.normalize_variant_row(throw_row);
            for (tag, p) in var.cases {
                self.record_throw_case(tag, p, span);
            }
            match var.tail {
                RowTail::Param(tp) => {
                    self.ambient
                        .throw_open_tails
                        .push((RowTail::Param(tp), span));
                }
                RowTail::Infer(rv) => {
                    self.ambient.throw_capture_vars.push((rv, span));
                }
                RowTail::Closed | RowTail::Error => {}
            }
        }
        if (merge_ask || merge_throw)
            && matches!(flat.tail, EffectTail::Param(_) | EffectTail::Infer(_))
        {
            self.ambient.poly_tails.push((flat.tail, span));
        }
    }

    fn verify_fn_effects(
        &mut self,
        ambient: &AmbientEffects,
        decl_effects: &EffectRow,
        fn_name: &str,
        fn_span: Span,
        emit_unused_warnings: bool,
        allow_unhandled_throw: bool,
    ) {
        let decl = self.unify.normalize_effect_row(decl_effects);
        if decl.tail == EffectTail::Error {
            return;
        }

        // Flatten any late-linked `poly_tails` into concrete ask/throw requirements + remaining tails
        let mut req_ask = ambient.ask_fields.clone();
        let mut req_open_ask = ambient.ask_open_tails.clone();
        let mut req_performed_ask = ambient.performed_ask_span;
        let mut req_throw = ambient.throw_cases.clone();
        let mut req_open_throw = ambient.throw_open_tails.clone();
        let mut req_poly_tails: Vec<(EffectTail, Span)> = Vec::new();
        for &(pt, pspan) in &ambient.poly_tails {
            let resolved = self
                .unify
                .normalize_effect_row(&EffectRow::new(None, None, pt));
            if let Some(ar) = resolved.ask {
                req_performed_ask.get_or_insert(pspan);
                let rec = self.unify.normalize_record_row(&ar);
                for (k, v) in rec.fields {
                    if let Some(&(prev, _)) = req_ask.get(&k) {
                        self.unify_in_container(prev, v, pspan);
                    } else {
                        req_ask.insert(k, (v, pspan));
                    }
                }
                match rec.tail {
                    RowTail::Param(tp) => {
                        req_open_ask.push((RowTail::Param(tp), pspan));
                    }
                    RowTail::Infer(rv) => {
                        self.unify.close_record_row_var(rv);
                    }
                    RowTail::Closed | RowTail::Error => {}
                }
            }
            if let Some(vr) = resolved.throw {
                let var = self.unify.normalize_variant_row(&vr);
                for (tag, p) in var.cases {
                    if let Some(&(prev_p, _)) = req_throw.get(&tag) {
                        match (prev_p, p) {
                            (Some(t1), Some(t2)) => self.unify_in_container(t1, t2, pspan),
                            (None, None) => {}
                            _ => {
                                let tname = self.interner.resolve(tag).to_owned();
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0312,
                                        format!(
                                            "thrown variant `#{tname}` payload mismatch in `{fn_name}`"
                                        ),
                                    )
                                    .with_primary_label(pspan, "payload mismatch"),
                                );
                            }
                        }
                    } else {
                        req_throw.insert(tag, (p, pspan));
                    }
                }
                match var.tail {
                    RowTail::Param(tp) => {
                        req_open_throw.push((RowTail::Param(tp), pspan));
                    }
                    RowTail::Infer(rv) => {
                        self.unify.close_variant_row_var(rv);
                    }
                    RowTail::Closed | RowTail::Error => {}
                }
            }
            if matches!(resolved.tail, EffectTail::Param(_)) {
                req_poly_tails.push((resolved.tail, pspan));
            }
        }

        // 1. Validate `Ask` requirements (E0401)
        let decl_ask = decl
            .ask
            .as_ref()
            .map(|r| self.unify.normalize_record_row(r));
        let mut used_ask = fx_index_set();
        for (field, (req_ty, req_span)) in &req_ask {
            if let Some(da) = &decl_ask
                && let Some(&decl_ty) = da.fields.get(field)
            {
                used_ask.insert(*field);
                // `Ask` field is a contravariant input provided by caller (`decl_ty <: req_ty`),
                // stored inside `$ctx` with no ABI adapter.
                self.unify_in_container(*req_ty, decl_ty, *req_span);
            } else {
                let fname = self.interner.resolve(*field).to_owned();
                let ty_str = self.state.tys.display(*req_ty, self.interner);
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0401,
                        format!("undeclared `Ask` context field `{fname}` required in `{fn_name}`"),
                    )
                    .with_primary_label(*req_span, "context field required here")
                    .with_note(format!(
                        "add `Ask<{{ {fname}: {ty_str} }}>` to the effect signature of `{fn_name}`"
                    )),
                );
            }
        }
        for (tail, aspan) in &req_open_ask {
            if decl_ask.as_ref().is_none_or(|da| da.tail != *tail) {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0401,
                        format!("undeclared polymorphic `Ask` row tail required in `{fn_name}`"),
                    )
                    .with_primary_label(*aspan, "polymorphic `Ask` context required here"),
                );
            }
        }
        if req_ask.is_empty()
            && req_open_ask.is_empty()
            && let Some(aspan) = req_performed_ask
            && decl_ask.is_none()
        {
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0401,
                    format!("undeclared `Ask<{{}}>` context required in `{fn_name}`"),
                )
                .with_primary_label(aspan, "`Ask` context required here")
                .with_note(format!(
                    "add `Ask<{{}}>` to the effect signature of `{fn_name}` or wrap with `provide {{}} {{ ... }}`"
                )),
            );
        }
        if emit_unused_warnings
            && decl.tail == EffectTail::Closed
            && req_poly_tails.is_empty()
            && req_open_ask.is_empty()
            && let Some(da) = &decl_ask
        {
            for &field in da.fields.keys() {
                if !used_ask.contains(&field) {
                    let fname = self.interner.resolve(field).to_owned();
                    self.state.diagnostics.push(
                        Diagnostic::warning(
                            ErrorCode::W0401,
                            format!("declared `Ask` field `{fname}` is never used in `{fn_name}`"),
                        )
                        .with_primary_label(fn_span, "unused `Ask` declaration"),
                    );
                }
            }
        }

        // 2. Validate `Throw` requirements (E0402)
        let decl_throw = decl
            .throw
            .as_ref()
            .map(|v| self.unify.normalize_variant_row(v));
        let mut used_throw = fx_index_set();
        for (tag, (req_payload, req_span)) in &req_throw {
            if let Some(dt) = &decl_throw
                && let Some(&decl_payload) = dt.cases.get(tag)
            {
                used_throw.insert(*tag);
                match (decl_payload, *req_payload) {
                    (Some(t1), Some(t2)) => self.unify_in_container(t1, t2, *req_span),
                    (None, None) => {}
                    _ => {
                        let tname = self.interner.resolve(*tag).to_owned();
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0312,
                                format!(
                                    "thrown variant `#{tname}` payload does not match signature of `{fn_name}`"
                                ),
                            )
                            .with_primary_label(*req_span, "payload mismatch"),
                        );
                    }
                }
            } else if !allow_unhandled_throw {
                let tname = self.interner.resolve(*tag).to_owned();
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0402,
                        format!("undeclared `Throw` variant `#{tname}` in `{fn_name}`"),
                    )
                    .with_primary_label(*req_span, "error thrown or propagated here")
                    .with_note(format!(
                        "add `Throw<[#{tname}]>` to the effect signature of `{fn_name}` or catch it with `try ... catch`"
                    )),
                );
            }
        }
        for (tail, tspan) in &req_open_throw {
            let covered_by_decl = decl_throw.as_ref().is_some_and(|dt| dt.tail == *tail)
                || matches!(*tail, RowTail::Param(tp) if decl.tail == EffectTail::Param(tp));
            if !covered_by_decl && !allow_unhandled_throw {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0402,
                        format!("undeclared polymorphic `Throw` row tail in `{fn_name}`"),
                    )
                    .with_primary_label(*tspan, "polymorphic error thrown here"),
                );
            }
        }
        if !allow_unhandled_throw {
            for &(tp, tspan) in &ambient.throw_ty_params {
                let tp_name = self
                    .interner
                    .resolve(self.resolved.type_params[tp.0 as usize].name)
                    .to_owned();
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0402,
                        format!(
                            "cannot propagate unconstrained error type parameter `{tp_name}` in `{fn_name}`"
                        ),
                    )
                    .with_primary_label(tspan, "unconstrained `Task` error awaited here")
                    .with_note("use a variant row parameter `Task<T, [..E]>` with `Throw<[..E]>`, or catch all errors with `try ... catch`"),
                );
            }
        }
        if emit_unused_warnings
            && decl.tail == EffectTail::Closed
            && req_poly_tails.is_empty()
            && req_open_throw.is_empty()
            && let Some(dt) = &decl_throw
        {
            for &tag in dt.cases.keys() {
                if !used_throw.contains(&tag) {
                    let tname = self.interner.resolve(tag).to_owned();
                    self.state.diagnostics.push(
                        Diagnostic::warning(
                            ErrorCode::W0402,
                            format!(
                                "declared `Throw` variant `#{tname}` is never thrown in `{fn_name}`"
                            ),
                        )
                        .with_primary_label(fn_span, "unused `Throw` declaration"),
                    );
                }
            }
        }

        // 3. Validate abstract effect row tails (`..E`)
        for (pt, pspan) in req_poly_tails {
            if decl.tail != pt {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0401,
                        format!("undeclared effect row variable propagated in `{fn_name}`"),
                    )
                    .with_primary_label(pspan, "effect row variable not in function signature"),
                );
            }
        }
    }

    fn fn_abi_from_ty(&mut self, ty: TyId) -> Option<FnRuntimeAbi> {
        let head = self.expand_head(ty);
        match self.state.tys.get(head).clone() {
            TyKind::Fn {
                is_async,
                params,
                ret,
                effects,
            } => {
                let abi = self.unify.effect_row_abi(&effects);
                Some(self.build_runtime_abi(is_async, abi, &params, ret))
            }
            _ => None,
        }
    }

    fn expr_runtime_abi(&mut self, expr: &TirExpr) -> Option<FnRuntimeAbi> {
        match &expr.kind {
            TirExprKind::DefRef(def_id) => self
                .state
                .fn_schemes
                .get(def_id)
                .map(|s| s.runtime_abi.clone()),
            TirExprKind::Local(lid) => self
                .local_fn_abis
                .get(lid)
                .cloned()
                .or_else(|| self.fn_abi_from_ty(expr.ty)),
            TirExprKind::Closure { is_async, abi, .. } => {
                let mut rabi = self.fn_abi_from_ty(expr.ty)?;
                rabi.is_async = *is_async;
                rabi.abi = *abi;
                Some(rabi)
            }
            TirExprKind::EffectAdapt {
                is_async,
                outer_abi,
                param_adapts,
                ret_adapt,
                ..
            } => {
                let mut rabi = self.fn_abi_from_ty(expr.ty).unwrap_or(FnRuntimeAbi {
                    is_async: *is_async,
                    abi: *outer_abi,
                    param_abis: Vec::new(),
                    ret_abi: None,
                });
                rabi.is_async = *is_async;
                rabi.abi = *outer_abi;
                for (idx, pa) in param_adapts.iter().enumerate() {
                    if let FnParamAdapt::AdaptFn {
                        outer_abi: p_out,
                        param_count,
                        ..
                    } = pa
                        && let Some(slot) = rabi.param_abis.get_mut(idx)
                    {
                        *slot = Some((*p_out, *param_count));
                    }
                }
                if let Some(ra) = ret_adapt {
                    rabi.ret_abi = Some((ra.outer_abi, ra.param_count));
                }
                Some(rabi)
            }
            _ => self.fn_abi_from_ty(expr.ty),
        }
    }

    fn adapt_fn_expr(&mut self, mut expr: TirExpr, target: &FnRuntimeAbi) -> TirExpr {
        let Some(actual) = self.expr_runtime_abi(&expr) else {
            return expr;
        };
        let outer_abi = target.abi;
        let inner_abi = actual.abi;
        let param_adapts: Vec<FnParamAdapt> = target
            .param_abis
            .iter()
            .enumerate()
            .map(|(idx, &t_opt)| {
                let a_opt = actual.param_abis.get(idx).copied().flatten();
                match (t_opt, a_opt) {
                    (Some((t_abi, pcount)), Some((a_abi, _))) if t_abi != a_abi => {
                        FnParamAdapt::AdaptFn {
                            outer_abi: t_abi,
                            inner_abi: a_abi,
                            param_count: pcount,
                        }
                    }
                    _ => FnParamAdapt::Pass,
                }
            })
            .collect();
        let ret_adapt = match (target.ret_abi, actual.ret_abi) {
            (Some((t_abi, pcount)), Some((a_abi, _))) if t_abi != a_abi => {
                Some(Box::new(FnReturnAdapt {
                    outer_abi: t_abi,
                    inner_abi: a_abi,
                    param_count: pcount,
                }))
            }
            _ => None,
        };

        let all_pass = param_adapts.iter().all(|p| matches!(p, FnParamAdapt::Pass));
        if outer_abi == inner_abi && all_pass && ret_adapt.is_none() {
            return expr;
        }
        // Fast path: inline `Pure` closure upgraded directly to `WithCtx` with zero wrapper overhead
        if outer_abi == EffectAbi::WithCtx
            && inner_abi == EffectAbi::Pure
            && all_pass
            && ret_adapt.is_none()
            && let TirExprKind::Closure { abi, .. } = &mut expr.kind
        {
            *abi = EffectAbi::WithCtx;
            return expr;
        }

        let ty = expr.ty;
        let span = expr.span;
        TirExpr {
            ty,
            span,
            kind: TirExprKind::EffectAdapt {
                inner: Box::new(expr),
                is_async: actual.is_async || target.is_async,
                outer_abi,
                inner_abi,
                param_adapts,
                ret_adapt,
            },
        }
    }

    fn normalize_tir_expr(&mut self, expr: &mut TirExpr) {
        expr.ty = self.unify.normalize(&mut self.state.tys, expr.ty);
        match &mut expr.kind {
            TirExprKind::Variant { payload, .. } => {
                if let Some(p) = payload {
                    self.normalize_tir_expr(p);
                }
            }
            TirExprKind::Record { spread, fields } => {
                if let Some(s) = spread {
                    self.normalize_tir_expr(s);
                }
                for (_, v) in fields {
                    self.normalize_tir_expr(v);
                }
            }
            TirExprKind::Array(xs) | TirExprKind::Tuple(xs) => {
                for x in xs {
                    self.normalize_tir_expr(x);
                }
            }
            TirExprKind::Unary { expr: inner, .. }
            | TirExprKind::Throw(inner)
            | TirExprKind::Await(inner)
            | TirExprKind::EffectAdapt { inner, .. } => self.normalize_tir_expr(inner),
            TirExprKind::Binary { lhs, rhs, .. } => {
                self.normalize_tir_expr(lhs);
                self.normalize_tir_expr(rhs);
            }
            TirExprKind::Field { base, .. } => self.normalize_tir_expr(base),
            TirExprKind::Call { callee, args, .. } => {
                self.normalize_tir_expr(callee);
                for a in args {
                    self.normalize_tir_expr(a);
                }
            }
            TirExprKind::Block { stmts, tail } => {
                for s in stmts {
                    self.normalize_tir_stmt(s);
                }
                if let Some(t) = tail {
                    self.normalize_tir_expr(t);
                }
            }
            TirExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.normalize_tir_expr(cond);
                self.normalize_tir_expr(then_branch);
                if let Some(e) = else_branch {
                    self.normalize_tir_expr(e);
                }
            }
            TirExprKind::Match {
                scrutinee,
                scrutinee_ty,
                arms,
            } => {
                self.normalize_tir_expr(scrutinee);
                *scrutinee_ty = self.unify.normalize(&mut self.state.tys, *scrutinee_ty);
                for arm in arms {
                    if let Some(g) = &mut arm.guard {
                        self.normalize_tir_expr(g);
                    }
                    self.normalize_tir_expr(&mut arm.body);
                }
            }
            TirExprKind::Try {
                body,
                scrutinee_ty,
                arms,
                ..
            } => {
                self.normalize_tir_expr(body);
                *scrutinee_ty = self.unify.normalize(&mut self.state.tys, *scrutinee_ty);
                for arm in arms {
                    if let Some(g) = &mut arm.guard {
                        self.normalize_tir_expr(g);
                    }
                    self.normalize_tir_expr(&mut arm.body);
                }
            }
            TirExprKind::Provide { env, body, .. } => {
                self.normalize_tir_expr(env);
                self.normalize_tir_expr(body);
            }
            TirExprKind::Closure { params, body, .. } => {
                for (_, _, pty) in params {
                    *pty = self.unify.normalize(&mut self.state.tys, *pty);
                }
                self.normalize_tir_expr(body);
            }
            TirExprKind::Literal(_)
            | TirExprKind::Local(_)
            | TirExprKind::DefRef(_)
            | TirExprKind::StdBuiltin(_)
            | TirExprKind::PerformAsk
            | TirExprKind::Error => {}
        }
    }

    fn normalize_tir_stmt(&mut self, stmt: &mut TirStmt) {
        match stmt {
            TirStmt::Let { value, .. }
            | TirStmt::Assign { value, .. }
            | TirStmt::Expr(value)
            | TirStmt::Throw(value) => {
                self.normalize_tir_expr(value);
            }
            TirStmt::For { iter, body, .. } => {
                self.normalize_tir_expr(iter);
                self.normalize_tir_expr(body);
            }
            TirStmt::While { cond, body } => {
                self.normalize_tir_expr(cond);
                self.normalize_tir_expr(body);
            }
            TirStmt::Return(e) => {
                if let Some(expr) = e {
                    self.normalize_tir_expr(expr);
                }
            }
            TirStmt::Break | TirStmt::Continue => {}
        }
    }

    pub(crate) fn check_expr(&mut self, expr_id: ExprId, expected: TyId) -> TirExpr {
        let span = self.hir.source_map.expr_span(expr_id);
        let expected_norm = self.unify.resolve(&self.state.tys, expected);
        let expected_head = self.expand_head(expected_norm);

        match &self.hir.exprs[expr_id] {
            Expr::Block { stmts, tail } => {
                // Disambiguate 1-field shorthand record literal `{ ident }` (e.g. `#Bank({ bankCode })` in Spec §10)
                // when the expression is in value position (not a structural fn/if/try/provide body) and
                // expected type is a 1-field closed record `{ ident: FieldTy }` whose field type is not a record matching `ident`.
                if self.structural_body_expr != Some(expr_id)
                    && stmts.is_empty()
                    && let Some(tail_id) = *tail
                    && let Expr::Path(segs) = &self.hir.exprs[tail_id]
                    && segs.len() == 1
                    && let TyKind::Record(row) = self.state.tys.get(expected_head).clone()
                {
                    let flat = self.unify.normalize_record_row(&row);
                    let field_sym = segs[0];
                    if flat.tail == RowTail::Closed
                        && flat.fields.len() == 1
                        && let Some(&exp_fty) = flat.fields.get(&field_sym)
                    {
                        let ident_already_matches_record = self
                            .rf
                            .expr_res
                            .get(&tail_id)
                            .and_then(|res| match res {
                                Res::Local(lid) => self.local_tys.get(lid).copied(),
                                Res::Def(_, did) => self.state.def_tys.get(did).copied(),
                                _ => None,
                            })
                            .is_some_and(|t| {
                                let h = self.expand_head(t);
                                if let TyKind::Record(r) = self.state.tys.get(h).clone() {
                                    let rf_flat = self.unify.normalize_record_row(&r);
                                    rf_flat.tail == RowTail::Closed
                                        && rf_flat.fields.len() == 1
                                        && rf_flat.fields.contains_key(&field_sym)
                                } else {
                                    false
                                }
                            });
                        if !ident_already_matches_record {
                            self.state
                                .shorthand_record_exprs
                                .insert((self.hir.file, expr_id), field_sym);
                            let val = self.check_expr(tail_id, exp_fty);
                            return TirExpr {
                                ty: expected_norm,
                                span,
                                kind: TirExprKind::Record {
                                    spread: None,
                                    fields: vec![(field_sym, val)],
                                },
                            };
                        }
                    }
                }
                self.state
                    .shorthand_record_exprs
                    .shift_remove(&(self.hir.file, expr_id));
                let mut tir_stmts = Vec::with_capacity(stmts.len());
                let mut diverges = false;
                for &stmt_id in stmts {
                    let s = self.check_stmt(stmt_id);
                    if matches!(
                        s,
                        TirStmt::Return(_) | TirStmt::Throw(_) | TirStmt::Break | TirStmt::Continue
                    ) {
                        diverges = true;
                    }
                    tir_stmts.push(s);
                }
                let (tir_tail, block_ty) = if let Some(t) = tail {
                    let te = self.check_expr(*t, expected_norm);
                    let ty = te.ty;
                    (Some(Box::new(te)), ty)
                } else if diverges {
                    (None, self.state.tys.never)
                } else {
                    self.unify(expected_norm, self.state.tys.unit, span);
                    (None, self.state.tys.unit)
                };
                return TirExpr {
                    ty: block_ty,
                    span,
                    kind: TirExprKind::Block {
                        stmts: tir_stmts,
                        tail: tir_tail,
                    },
                };
            }
            Expr::If {
                is_comptime,
                cond,
                then_branch,
                else_branch,
            } => {
                if *is_comptime {
                    return self.check_comptime_if(
                        *cond,
                        *then_branch,
                        *else_branch,
                        Some(expected_norm),
                        span,
                    );
                }
                let tir_cond = self.check_expr(*cond, self.state.tys.bool);
                if let Some(else_id) = else_branch {
                    let prev_sb = self.structural_body_expr.replace(*then_branch);
                    let tir_then = self.check_expr(*then_branch, expected_norm);
                    self.structural_body_expr = Some(*else_id);
                    let tir_else = self.check_expr(*else_id, expected_norm);
                    self.structural_body_expr = prev_sb;
                    return TirExpr {
                        ty: expected_norm,
                        span,
                        kind: TirExprKind::If {
                            cond: Box::new(tir_cond),
                            then_branch: Box::new(tir_then),
                            else_branch: Some(Box::new(tir_else)),
                        },
                    };
                }
                let prev_sb = self.structural_body_expr.replace(*then_branch);
                let tir_then = self.check_expr(*then_branch, self.state.tys.unit);
                self.structural_body_expr = prev_sb;
                self.unify(expected_norm, self.state.tys.unit, span);
                return TirExpr {
                    ty: self.state.tys.unit,
                    span,
                    kind: TirExprKind::If {
                        cond: Box::new(tir_cond),
                        then_branch: Box::new(tir_then),
                        else_branch: None,
                    },
                };
            }
            Expr::Match { scrutinee, arms } => {
                return self.check_match(*scrutinee, arms, Some(expected_norm), span);
            }
            Expr::Try { .. } => {
                return self.check_try(expr_id, Some(expected_norm), span);
            }
            Expr::Provide { .. } => {
                return self.check_provide(expr_id, Some(expected_norm), span);
            }
            _ => {}
        }

        match (
            &self.hir.exprs[expr_id],
            self.state.tys.get(expected_head).clone(),
        ) {
            (Expr::Variant { tag, payload }, TyKind::Variant(row)) => {
                let flat = self.unify.normalize_variant_row(&row);
                if let Some(&exp_payload) = flat.cases.get(tag) {
                    let tir_payload = match (exp_payload, payload) {
                        (Some(exp_pty), Some(p_expr)) => {
                            Some(Box::new(self.check_expr(*p_expr, exp_pty)))
                        }
                        (None, None) => None,
                        (None, Some(p_expr)) => {
                            let pe = self.synth_expr(*p_expr);
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0312,
                                    format!(
                                        "variant tag `#{}` does not take a payload",
                                        self.interner.resolve(*tag)
                                    ),
                                )
                                .with_primary_label(span, "unexpected payload"),
                            );
                            Some(Box::new(pe))
                        }
                        (Some(_), None) => {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0312,
                                    format!(
                                        "variant tag `#{}` expects a payload",
                                        self.interner.resolve(*tag)
                                    ),
                                )
                                .with_primary_label(span, "missing payload"),
                            );
                            None
                        }
                    };
                    return TirExpr {
                        ty: expected_norm,
                        span,
                        kind: TirExprKind::Variant {
                            tag: *tag,
                            payload: tir_payload,
                        },
                    };
                }
            }
            (
                Expr::Closure {
                    is_async,
                    params,
                    ret_ty,
                    effects: decl_eff_items,
                    body,
                },
                TyKind::Fn {
                    is_async: exp_async,
                    params: exp_params,
                    ret: exp_ret,
                    effects: exp_effects,
                },
            ) => {
                if *is_async != exp_async || params.len() != exp_params.len() {
                    let synthesized = self.synth_expr(expr_id);
                    self.unify(expected_norm, synthesized.ty, span);
                    return synthesized;
                }
                let mut tir_params = Vec::new();
                for (idx, (p, &exp_pty)) in params.iter().zip(&exp_params).enumerate() {
                    let pty = if let Some(ann) = p.ty {
                        let ann_ty = self.lower_type_expr(ann);
                        // Contravariant function parameter (`exp_pty <: ann_ty`) at `fn_depth = 1`
                        // so depth-1 ABI differences are adapted while depth >= 2 are rejected.
                        self.unify.enter_fn_depth();
                        self.unify(ann_ty, exp_pty, Span::new(self.hir.file, p.range));
                        self.unify.exit_fn_depth();
                        ann_ty
                    } else {
                        exp_pty
                    };
                    if let Some(&lid) = self.rf.closure_param_locals.get(&(expr_id, idx))
                        && let Some(pname) = p.name
                    {
                        self.local_tys.insert(lid, pty);
                        if let Some(p_rabi) = self.fn_abi_from_ty(pty) {
                            self.local_fn_abis.insert(lid, p_rabi);
                        }
                        tir_params.push((lid, pname, pty));
                    }
                }
                let target_ret = if let Some(r_ann) = ret_ty {
                    let ann_ret = self.lower_type_expr(*r_ann);
                    self.unify.enter_fn_depth();
                    self.unify(exp_ret, ann_ret, span);
                    self.unify.exit_fn_depth();
                    ann_ret
                } else {
                    exp_ret
                };
                let (tir_body, actual_effects) = self.check_closure_body(
                    *is_async,
                    decl_eff_items,
                    *body,
                    Some(target_ret),
                    span,
                );
                let exp_abi_before = self.unify.effect_row_abi(&exp_effects);
                let ctx = UnifyCtx {
                    interner: self.interner,
                    transparent_scopes: &self.transparent_scopes,
                    param_lacks: &self.current_param_lacks,
                };
                self.unify.unify_effect_rows(
                    &mut self.state.tys,
                    ctx,
                    &exp_effects,
                    &actual_effects,
                    span,
                    &mut self.state.diagnostics,
                );
                let closure_abi = if exp_abi_before == EffectAbi::WithCtx
                    || self.unify.effect_row_abi(&actual_effects) == EffectAbi::WithCtx
                {
                    EffectAbi::WithCtx
                } else {
                    EffectAbi::Pure
                };
                let actual_param_tys: Vec<TyId> = tir_params.iter().map(|&(_, _, t)| t).collect();
                let actual_fn_ty = self.state.tys.alloc(TyKind::Fn {
                    is_async: *is_async,
                    params: actual_param_tys,
                    ret: target_ret,
                    effects: actual_effects,
                });
                let closure_expr = TirExpr {
                    ty: actual_fn_ty,
                    span,
                    kind: TirExprKind::Closure {
                        is_async: *is_async,
                        abi: closure_abi,
                        params: tir_params,
                        body: Box::new(tir_body),
                    },
                };
                let target_rabi =
                    self.build_runtime_abi(*is_async, closure_abi, &exp_params, exp_ret);
                let mut adapted = self.adapt_fn_expr(closure_expr, &target_rabi);
                adapted.ty = expected_norm;
                return adapted;
            }
            (Expr::Array(elems), TyKind::Array(exp_elem)) => {
                let mut tir_elems = Vec::with_capacity(elems.len());
                for &e in elems {
                    tir_elems.push(self.check_expr(e, exp_elem));
                }
                return TirExpr {
                    ty: expected_norm,
                    span,
                    kind: TirExprKind::Array(tir_elems),
                };
            }
            (Expr::Tuple(elems), TyKind::Tuple(exp_elems)) if elems.len() == exp_elems.len() => {
                let mut tir_elems = Vec::with_capacity(elems.len());
                for (&e, &et) in elems.iter().zip(&exp_elems) {
                    tir_elems.push(self.check_expr(e, et));
                }
                return TirExpr {
                    ty: expected_norm,
                    span,
                    kind: TirExprKind::Tuple(tir_elems),
                };
            }
            (
                Expr::Record {
                    spread: None,
                    fields,
                },
                TyKind::Record(row),
            ) => {
                let flat = self.unify.normalize_record_row(&row);
                let mut tir_fields = Vec::with_capacity(fields.len());
                let mut field_tys = fx_index_map();
                let mut seen_literal_fields = fx_index_set();
                for &(name, val_id) in fields {
                    let (val, fty) = if let Some(&exp_fty) = flat.fields.get(&name) {
                        (self.check_expr(val_id, exp_fty), exp_fty)
                    } else {
                        let v = self.synth_expr(val_id);
                        let t = v.ty;
                        (v, t)
                    };
                    if !seen_literal_fields.insert(name) {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "duplicate field `{}` in record literal",
                                    self.interner.resolve(name)
                                ),
                            )
                            .with_primary_label(val.span, "duplicate record field"),
                        );
                    }
                    field_tys.insert(name, fty);
                    tir_fields.push((name, val));
                }
                let actual_rec = self
                    .state
                    .tys
                    .alloc(TyKind::Record(RecordRow::closed(field_tys)));
                self.unify(expected_norm, actual_rec, span);
                return TirExpr {
                    ty: expected_norm,
                    span,
                    kind: TirExprKind::Record {
                        spread: None,
                        fields: tir_fields,
                    },
                };
            }
            _ => {}
        }

        let expr = self.synth_expr(expr_id);
        let expr_head = self.expand_head(expr.ty);
        // Directional bottom-type coercion: diverging (`Never`) expressions satisfy any expected type,
        // while non-`Never` expressions are NEVER silently coerced into `Never`!
        if !matches!(self.state.tys.get(expr_head), TyKind::Never) {
            let expected_was_fn = matches!(self.state.tys.get(expected_head), TyKind::Fn { .. });
            self.unify(expected_norm, expr.ty, span);
            // Compute the target ABI AFTER unification so unpinned effect inference variables
            // (`..?ev`) in `expected` reflect their resolved ABI instead of stale `Pure`.
            // If `expected_norm` still carries an uncommitted `..?ev` where `actual` is `WithCtx`,
            // pin `ev` rather than stripping `WithCtx -> Pure` prematurely.
            if expected_was_fn {
                if let Some(actual_rabi) = self.expr_runtime_abi(&expr) {
                    self.pin_uncommitted_eff_vars_matching_actual(expected_norm, &actual_rabi);
                }
                if let Some(target_rabi) = self.fn_abi_from_ty(expected_norm) {
                    let mut adapted = self.adapt_fn_expr(expr, &target_rabi);
                    adapted.ty = expected_norm;
                    return adapted;
                }
            }
        }
        expr
    }

    fn check_match(
        &mut self,
        scrutinee_id: ExprId,
        arms: &[MatchArm],
        expected: Option<TyId>,
        span: Span,
    ) -> TirExpr {
        let scrutinee = self.synth_expr(scrutinee_id);
        let scrutinee_ty = self.unify.normalize(&mut self.state.tys, scrutinee.ty);
        let mut inferred_res: Option<TyId> = expected;

        let mut handled_tags: FxIndexSet<Symbol> = fx_index_set();
        let mut tir_arms = Vec::with_capacity(arms.len());

        for arm in arms {
            let arm_span = Span::new(self.hir.file, arm.range);

            // Row Narrowing: catch-all binder after unguarded variant tag arms gets remaining row!
            let narrowed_ty =
                self.compute_row_narrowed_ty(scrutinee_ty, arm.pat, &handled_tags, false);
            let pat_ty = narrowed_ty.unwrap_or(scrutinee_ty);
            let tir_pat = self.bind_pat_ty(arm.pat, pat_ty, true);

            // Only unguarded irrefutable top-level variant tag patterns narrow subsequent arms
            if arm.guard.is_none() {
                self.record_handled_variant_tags(arm.pat, &mut handled_tags);
            }

            let tir_guard = arm.guard.map(|g| self.check_expr(g, self.state.tys.bool));
            let tir_body = if let Some(target_ty) = inferred_res {
                self.check_expr(arm.body, target_ty)
            } else {
                let body = self.synth_expr(arm.body);
                let body_head = self.expand_head(body.ty);
                if !matches!(self.state.tys.get(body_head), TyKind::Never) {
                    inferred_res = Some(body.ty);
                }
                body
            };

            tir_arms.push(TirMatchArm {
                pat: tir_pat,
                guard: tir_guard,
                body: tir_body,
                span: arm_span,
            });
        }

        let final_scrut_ty = self.unify.normalize(&mut self.state.tys, scrutinee_ty);
        let raw_res_ty = inferred_res.unwrap_or(if arms.is_empty() {
            self.state.tys.unit
        } else {
            self.state.tys.never
        });
        let final_res_ty = self.unify.normalize(&mut self.state.tys, raw_res_ty);
        TirExpr {
            ty: final_res_ty,
            span,
            kind: TirExprKind::Match {
                scrutinee: Box::new(scrutinee),
                scrutinee_ty: final_scrut_ty,
                arms: tir_arms,
            },
        }
    }

    fn compute_row_narrowed_ty(
        &mut self,
        scrut_ty: TyId,
        pat_id: PatId,
        handled_tags: &FxIndexSet<Symbol>,
        has_extra_open_tail: bool,
    ) -> Option<TyId> {
        if handled_tags.is_empty() || !matches!(self.hir.pats[pat_id], Pat::Ident(_)) {
            return None;
        }
        let head = self.expand_head(scrut_ty);
        let TyKind::Variant(row) = self.state.tys.get(head).clone() else {
            return None;
        };
        let flat = self.unify.normalize_variant_row(&row);
        let mut remaining = fx_index_map();
        for (tag, payload) in flat.cases {
            if !handled_tags.contains(&tag) {
                remaining.insert(tag, payload);
            }
        }
        if remaining.is_empty() && flat.tail == RowTail::Closed && !has_extra_open_tail {
            return Some(self.state.tys.never);
        }
        if has_extra_open_tail {
            return None;
        }
        Some(
            self.state
                .tys
                .alloc(TyKind::Variant(VariantRow::open(remaining, flat.tail))),
        )
    }

    fn record_handled_variant_tags(&self, pat_id: PatId, handled: &mut FxIndexSet<Symbol>) {
        match &self.hir.pats[pat_id] {
            Pat::Variant { tag, payload } => {
                let payload_irref = payload.is_none_or(|p| self.is_pat_irrefutable(p));
                if payload_irref {
                    handled.insert(*tag);
                }
            }
            Pat::Or(alts) => {
                for &alt in alts {
                    self.record_handled_variant_tags(alt, handled);
                }
            }
            _ => {}
        }
    }

    fn is_pat_irrefutable(&self, pat_id: PatId) -> bool {
        match &self.hir.pats[pat_id] {
            Pat::Wildcard | Pat::Ident(_) | Pat::Error => true,
            Pat::Tuple(elems) => elems.iter().all(|&e| self.is_pat_irrefutable(e)),
            Pat::Record { fields, .. } => {
                fields.iter().all(|&(_, sub)| self.is_pat_irrefutable(sub))
            }
            Pat::Literal(Literal::Unit) => true,
            Pat::Literal(_) | Pat::Variant { .. } | Pat::Or(_) => false,
        }
    }

    pub(crate) fn synth_expr(&mut self, expr_id: ExprId) -> TirExpr {
        let span = self.hir.source_map.expr_span(expr_id);
        match &self.hir.exprs[expr_id] {
            Expr::Literal(lit) => {
                let ty = match lit {
                    Literal::Unit => self.state.tys.unit,
                    Literal::Bool(_) => self.state.tys.bool,
                    Literal::Int(_) => self.state.tys.int,
                    Literal::Float(_) => self.state.tys.float,
                    Literal::BigInt(_) => self.state.tys.bigint,
                    Literal::String(_) => self.state.tys.string,
                };
                TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::Literal(lit.clone()),
                }
            }
            Expr::Path(_) => {
                let res = self
                    .rf
                    .expr_res
                    .get(&expr_id)
                    .copied()
                    .unwrap_or(Res::Error);
                match res {
                    Res::Local(lid) => {
                        if let Some(cv) = self.comptime_env.locals.get(&lid).cloned() {
                            match cv {
                                ComptimeValue::TypeVal(_)
                                | ComptimeValue::FieldMeta { .. }
                                | ComptimeValue::VariantMeta { .. } => {
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0503,
                                            "compile-time metadata or `type` value cannot be used at runtime",
                                        )
                                        .with_primary_label(span, "comptime-only value"),
                                    );
                                    return TirExpr {
                                        ty: self.state.tys.error,
                                        span,
                                        kind: TirExprKind::Error,
                                    };
                                }
                                val => {
                                    let expected_ty = self
                                        .local_tys
                                        .get(&lid)
                                        .copied()
                                        .unwrap_or_else(|| self.comptime_value_ty(&val));
                                    return self.comptime_value_to_tir(val, expected_ty, span);
                                }
                            }
                        }
                        let ty = self
                            .local_tys
                            .get(&lid)
                            .copied()
                            .unwrap_or(self.state.tys.error);
                        TirExpr {
                            ty,
                            span,
                            kind: TirExprKind::Local(lid),
                        }
                    }
                    Res::Def(DefKind::Fn | DefKind::ExternFn, def_id) => {
                        if self.state.comptime_fns.contains(&def_id)
                            || self.state.comptime_type_fns.contains_key(&def_id)
                        {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0503,
                                    "`comptime` function cannot be used as a first-class runtime value; call it directly",
                                )
                                .with_primary_label(span, "erased `comptime` function used as value"),
                            );
                            return TirExpr {
                                ty: self.state.tys.error,
                                span,
                                kind: TirExprKind::Error,
                            };
                        }
                        let ty = self.instantiate_fn_value(def_id, span);
                        TirExpr {
                            ty,
                            span,
                            kind: TirExprKind::DefRef(def_id),
                        }
                    }
                    Res::Def(_, def_id) => {
                        let ty = self
                            .state
                            .def_tys
                            .get(&def_id)
                            .copied()
                            .unwrap_or(self.state.tys.error);
                        TirExpr {
                            ty,
                            span,
                            kind: TirExprKind::DefRef(def_id),
                        }
                    }
                    Res::StdFn(builtin) => {
                        if builtin.is_comptime_only() {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0503,
                                    "compile-time-only standard library function cannot be used as a first-class runtime value; call it directly",
                                )
                                .with_primary_label(
                                    span,
                                    "compile-time-only builtin used as value",
                                ),
                            );
                            return TirExpr {
                                ty: self.state.tys.error,
                                span,
                                kind: TirExprKind::Error,
                            };
                        }
                        let ty = self.std_builtin_ty(builtin);
                        if matches!(
                            builtin,
                            StdBuiltinFn::DictEmpty | StdBuiltinFn::DictGet | StdBuiltinFn::DictSet
                        ) {
                            self.record_dict_key_check_from_builtin(builtin, ty, span);
                        }
                        TirExpr {
                            ty,
                            span,
                            kind: TirExprKind::StdBuiltin(builtin),
                        }
                    }
                    _ => TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    },
                }
            }
            Expr::Variant { tag, payload } => {
                let (tir_payload, payload_ty) = match payload {
                    Some(p) => {
                        let pe = self.synth_expr(*p);
                        let pty = pe.ty;
                        (Some(Box::new(pe)), Some(pty))
                    }
                    None => (None, None),
                };
                let mut lacks = fx_index_set();
                lacks.insert(*tag);
                let rv = self.unify.fresh_row_var(RowKind::Variant, lacks);
                let mut cases = fx_index_map();
                cases.insert(*tag, payload_ty);
                let ty = self
                    .state
                    .tys
                    .alloc(TyKind::Variant(VariantRow::open(cases, RowTail::Infer(rv))));
                TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::Variant {
                        tag: *tag,
                        payload: tir_payload,
                    },
                }
            }
            Expr::Tuple(elems) => {
                let mut tir_elems = Vec::with_capacity(elems.len());
                let mut tys = Vec::with_capacity(elems.len());
                for &e in elems {
                    let te = self.synth_expr(e);
                    tys.push(te.ty);
                    tir_elems.push(te);
                }
                let ty = self.state.tys.alloc(TyKind::Tuple(tys));
                TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::Tuple(tir_elems),
                }
            }
            Expr::Array(elems) => {
                let elem_ty = self.unify.fresh_var(&mut self.state.tys);
                let mut tir_elems = Vec::with_capacity(elems.len());
                for &e in elems {
                    tir_elems.push(self.check_expr(e, elem_ty));
                }
                let resolved_elem = self.unify.normalize(&mut self.state.tys, elem_ty);
                let ty = self.state.tys.alloc(TyKind::Array(resolved_elem));
                TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::Array(tir_elems),
                }
            }
            Expr::Record { spread, fields } => {
                let mut field_tys = fx_index_map();
                let mut row_tail = RowTail::Closed;
                let tir_spread = if let Some(sp) = spread {
                    let sp_expr = self.synth_expr(*sp);
                    let sp_head = self.expand_head(sp_expr.ty);
                    match self.state.tys.get(sp_head).clone() {
                        TyKind::Record(row) => {
                            let flat = self.unify.normalize_record_row(&row);
                            field_tys = flat.fields;
                            row_tail = flat.tail;
                        }
                        TyKind::Infer(_) => {
                            let rv = self.unify.fresh_row_var(RowKind::Record, fx_index_set());
                            let open_rec = self.state.tys.alloc(TyKind::Record(RecordRow::open(
                                fx_index_map(),
                                RowTail::Infer(rv),
                            )));
                            self.unify(open_rec, sp_head, sp_expr.span);
                            row_tail = RowTail::Infer(rv);
                        }
                        TyKind::Error => {
                            row_tail = RowTail::Error;
                        }
                        _ => {
                            let found = self.state.tys.display(sp_head, self.interner);
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    format!("record spread requires a record, found `{found}`"),
                                )
                                .with_primary_label(sp_expr.span, "expected record"),
                            );
                            row_tail = RowTail::Error;
                        }
                    }
                    Some(Box::new(sp_expr))
                } else {
                    None
                };

                let mut tir_fields = Vec::with_capacity(fields.len());
                let mut seen_literal_fields = fx_index_set();
                for &(name, val_id) in fields {
                    let val = self.synth_expr(val_id);
                    if !seen_literal_fields.insert(name) {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "duplicate field `{}` in record literal",
                                    self.interner.resolve(name)
                                ),
                            )
                            .with_primary_label(val.span, "duplicate record field"),
                        );
                    }
                    let already_known = field_tys.contains_key(&name);
                    if !already_known {
                        match row_tail {
                            RowTail::Closed | RowTail::Error => {}
                            RowTail::Infer(rv) => {
                                self.enforce_row_lacks(
                                    rv,
                                    name,
                                    val.span,
                                    "cannot extend record row with duplicate field",
                                );
                            }
                            RowTail::Param(tp) => {
                                let allowed = self
                                    .current_param_lacks
                                    .get(&tp)
                                    .is_some_and(|s| s.contains(&name));
                                if !allowed {
                                    let tp_name = self
                                        .interner
                                        .resolve(self.resolved.type_params[tp.0 as usize].name)
                                        .to_owned();
                                    let fname = self.interner.resolve(name).to_owned();
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0311,
                                            format!(
                                                "cannot extend open row `..{tp_name}` with field `{fname}`: row lacks constraint `{tp_name} \\ {fname}` is not guaranteed by signature"
                                            ),
                                        )
                                        .with_primary_label(val.span, "potential duplicate field on open row"),
                                    );
                                }
                            }
                        }
                    }
                    field_tys.insert(name, val.ty);
                    tir_fields.push((name, val));
                }
                let ty = self
                    .state
                    .tys
                    .alloc(TyKind::Record(RecordRow::open(field_tys, row_tail)));
                TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::Record {
                        spread: tir_spread,
                        fields: tir_fields,
                    },
                }
            }
            Expr::Field { base, field } => {
                if matches!(self.hir.exprs[*base], Expr::Path(_))
                    && let Some(&Res::Local(lid)) = self.rf.expr_res.get(base)
                    && let Some(meta) = self.comptime_env.locals.get(&lid).cloned()
                {
                    let fname = self.interner.resolve(*field).to_owned();
                    match (meta, fname.as_str()) {
                        (ComptimeValue::FieldMeta { name, .. }, "name") => {
                            return TirExpr {
                                ty: self.state.tys.string,
                                span,
                                kind: TirExprKind::Literal(Literal::String(name)),
                            };
                        }
                        (ComptimeValue::VariantMeta { tag, .. }, "tag") => {
                            return TirExpr {
                                ty: self.state.tys.string,
                                span,
                                kind: TirExprKind::Literal(Literal::String(tag)),
                            };
                        }
                        (ComptimeValue::VariantMeta { has_payload, .. }, "hasPayload") => {
                            return TirExpr {
                                ty: self.state.tys.bool,
                                span,
                                kind: TirExprKind::Literal(Literal::Bool(has_payload)),
                            };
                        }
                        (
                            ComptimeValue::FieldMeta { .. } | ComptimeValue::VariantMeta { .. },
                            "ty" | "payloadTy",
                        ) => {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0503,
                                    format!(
                                        "compile-time type metadata `.{fname}` cannot be used as a runtime value"
                                    ),
                                )
                                .with_primary_label(span, "comptime-only type value"),
                            );
                            return TirExpr {
                                ty: self.state.tys.error,
                                span,
                                kind: TirExprKind::Error,
                            };
                        }
                        (
                            ComptimeValue::FieldMeta { .. } | ComptimeValue::VariantMeta { .. },
                            _,
                        ) => {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0310,
                                    format!("compile-time metadata has no field `{fname}`"),
                                )
                                .with_primary_label(span, "unknown metadata field"),
                            );
                            return TirExpr {
                                ty: self.state.tys.error,
                                span,
                                kind: TirExprKind::Error,
                            };
                        }
                        _ => {}
                    }
                }
                let base_expr = self.synth_expr(*base);
                let base_head = self.expand_head(base_expr.ty);
                let field_ty = match self.state.tys.get(base_head).clone() {
                    TyKind::Record(row) => {
                        let flat = self.unify.normalize_record_row(&row);
                        if let Some(&fty) = flat.fields.get(field) {
                            fty
                        } else if matches!(flat.tail, RowTail::Infer(_)) {
                            let fty = self.unify.fresh_var(&mut self.state.tys);
                            let mut lacks = fx_index_set();
                            lacks.insert(*field);
                            let rv = self.unify.fresh_row_var(RowKind::Record, lacks);
                            let mut req = fx_index_map();
                            req.insert(*field, fty);
                            let expected_rec = self
                                .state
                                .tys
                                .alloc(TyKind::Record(RecordRow::open(req, RowTail::Infer(rv))));
                            self.unify(expected_rec, base_head, span);
                            self.resolve_known_ask_captures();
                            self.unify.normalize(&mut self.state.tys, fty)
                        } else {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0310,
                                    format!(
                                        "record has no field `{}`",
                                        self.interner.resolve(*field)
                                    ),
                                )
                                .with_primary_label(span, "unknown field"),
                            );
                            self.state.tys.error
                        }
                    }
                    TyKind::Infer(_) => {
                        let fty = self.unify.fresh_var(&mut self.state.tys);
                        let mut lacks = fx_index_set();
                        lacks.insert(*field);
                        let rv = self.unify.fresh_row_var(RowKind::Record, lacks);
                        let mut req = fx_index_map();
                        req.insert(*field, fty);
                        let expected_rec = self
                            .state
                            .tys
                            .alloc(TyKind::Record(RecordRow::open(req, RowTail::Infer(rv))));
                        self.unify(expected_rec, base_head, span);
                        self.resolve_known_ask_captures();
                        self.unify.normalize(&mut self.state.tys, fty)
                    }
                    TyKind::Error => self.state.tys.error,
                    _ => {
                        let found = self.state.tys.display(base_head, self.interner);
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!(
                                    "cannot access field `{}` on non-record type `{found}`",
                                    self.interner.resolve(*field)
                                ),
                            )
                            .with_primary_label(span, "not a record"),
                        );
                        self.state.tys.error
                    }
                };
                TirExpr {
                    ty: field_ty,
                    span,
                    kind: TirExprKind::Field {
                        base: Box::new(base_expr),
                        field: *field,
                    },
                }
            }
            Expr::Unary { op, expr } => {
                let inner = self.synth_expr(*expr);
                let inner_head = self.expand_head(inner.ty);
                match op {
                    UnaryOp::Not => {
                        self.unify(self.state.tys.bool, inner.ty, inner.span);
                        TirExpr {
                            ty: self.state.tys.bool,
                            span,
                            kind: TirExprKind::Unary {
                                op: ResolvedUnaryOp::BoolNot,
                                expr: Box::new(inner),
                            },
                        }
                    }
                    UnaryOp::Neg => {
                        let resolved_op = match self.state.tys.get(inner_head) {
                            TyKind::Int => ResolvedUnaryOp::IntNeg,
                            TyKind::Float => ResolvedUnaryOp::FloatNeg,
                            TyKind::BigInt => ResolvedUnaryOp::BigIntNeg,
                            TyKind::Error => ResolvedUnaryOp::IntNeg,
                            TyKind::Infer(_) => {
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0340,
                                        "type annotation needed to resolve unary `-`",
                                    )
                                    .with_primary_label(span, "ambiguous operand type"),
                                );
                                ResolvedUnaryOp::IntNeg
                            }
                            _ => {
                                let found = self.state.tys.display(inner_head, self.interner);
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0341,
                                        format!("unary `-` cannot be applied to `{found}`"),
                                    )
                                    .with_primary_label(span, "expected numeric type"),
                                );
                                ResolvedUnaryOp::IntNeg
                            }
                        };
                        TirExpr {
                            ty: inner_head,
                            span,
                            kind: TirExprKind::Unary {
                                op: resolved_op,
                                expr: Box::new(inner),
                            },
                        }
                    }
                    UnaryOp::Await => {
                        if !self.ambient.is_async_ctx {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0420,
                                    "`await` can only be used inside an `async` function or `async` closure",
                                )
                                .with_primary_label(span, "`await` outside async context"),
                            );
                        }
                        let mut inner = inner;
                        let (ok_ty, err_ty) = match self.state.tys.get(inner_head).clone() {
                            TyKind::Task { ok, err } => (ok, err),
                            TyKind::Infer(_) => {
                                let ok = self.unify.fresh_var(&mut self.state.tys);
                                let err = self.unify.fresh_var(&mut self.state.tys);
                                let task_ty = self.state.tys.alloc(TyKind::Task { ok, err });
                                self.unify(task_ty, inner.ty, inner.span);
                                (ok, err)
                            }
                            TyKind::Error => (self.state.tys.error, self.state.tys.never),
                            _ => {
                                let found = self.state.tys.display(inner_head, self.interner);
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0300,
                                        format!("`await` expects `Task<T, E>`, found `{found}`"),
                                    )
                                    .with_primary_label(inner.span, "expected `Task`"),
                                );
                                (self.state.tys.error, self.state.tys.never)
                            }
                        };
                        self.merge_throw_ty(err_ty, span, true);
                        // Direct `await asyncFn(...)` omits the fallback `$yuzuSpawn(...)` wrapper.
                        if let TirExprKind::Call {
                            is_async_call: true,
                            immediate_await,
                            ..
                        } = &mut inner.kind
                        {
                            *immediate_await = true;
                        }
                        TirExpr {
                            ty: ok_ty,
                            span,
                            kind: TirExprKind::Await(Box::new(inner)),
                        }
                    }
                }
            }
            Expr::Binary { op, lhs, rhs } => self.synth_binary(*op, *lhs, *rhs, span),
            Expr::Call {
                callee,
                type_args,
                args,
            } => {
                // Intercept comptime builtins, `Json::decode`/`Json::encode`, `comptime fn`, and `fn<comptime T: type>`
                if matches!(self.hir.exprs[*callee], Expr::Path(_)) {
                    match self.rf.expr_res.get(callee).copied() {
                        Some(Res::StdFn(StdBuiltinFn::JsonDecode)) => {
                            return self.check_json_decode_call(type_args, args, span);
                        }
                        Some(Res::StdFn(StdBuiltinFn::JsonEncode)) => {
                            return self.check_json_encode_call(type_args, args, span);
                        }
                        Some(Res::StdFn(b)) if b.is_comptime_only() => {
                            return self.synth_comptime_builtin_call(expr_id, b, args, span);
                        }
                        Some(Res::Def(DefKind::Fn, def_id))
                            if self.state.comptime_fns.contains(&def_id) =>
                        {
                            if self.in_comptime_fn_def {
                                // Inside a `comptime fn` definition, statically typecheck calls to
                                // other/recursive `comptime fn`s without evaluating CTFE yet.
                                let cspan = self.hir.source_map.expr_span(*callee);
                                let ty =
                                    self.instantiate_fn(def_id, Some((expr_id, type_args)), span);
                                let callee_expr = TirExpr {
                                    ty,
                                    span: cspan,
                                    kind: TirExprKind::DefRef(def_id),
                                };
                                return self.finish_call_expr(callee_expr, args, span);
                            }
                            return self
                                .eval_comptime_fn_call(def_id, expr_id, type_args, args, span);
                        }
                        Some(Res::Def(DefKind::Fn, def_id))
                            if self.state.comptime_type_fns.contains_key(&def_id) =>
                        {
                            return self.specialize_user_comptime_fn_call(
                                def_id, expr_id, type_args, args, span,
                            );
                        }
                        _ => {}
                    }
                }

                // Directly instantiate generic `fn` / `extern fn` calls with any explicit `type_args`
                let callee_expr = if matches!(self.hir.exprs[*callee], Expr::Path(_))
                    && let Some(&Res::Def(DefKind::Fn | DefKind::ExternFn, def_id)) =
                        self.rf.expr_res.get(callee)
                {
                    let cspan = self.hir.source_map.expr_span(*callee);
                    let ty = self.instantiate_fn(def_id, Some((expr_id, type_args)), span);
                    TirExpr {
                        ty,
                        span: cspan,
                        kind: TirExprKind::DefRef(def_id),
                    }
                } else {
                    self.synth_expr(*callee)
                };

                self.finish_call_expr(callee_expr, args, span)
            }
            Expr::Block { stmts, tail } => {
                self.state
                    .shorthand_record_exprs
                    .shift_remove(&(self.hir.file, expr_id));
                let mut tir_stmts = Vec::with_capacity(stmts.len());
                let mut diverges = false;
                for &stmt_id in stmts {
                    let s = self.check_stmt(stmt_id);
                    if matches!(
                        s,
                        TirStmt::Return(_) | TirStmt::Throw(_) | TirStmt::Break | TirStmt::Continue
                    ) {
                        diverges = true;
                    }
                    tir_stmts.push(s);
                }
                let (tir_tail, block_ty) = if let Some(t) = tail {
                    let te = self.synth_expr(*t);
                    let ty = te.ty;
                    (Some(Box::new(te)), ty)
                } else if diverges {
                    (None, self.state.tys.never)
                } else {
                    (None, self.state.tys.unit)
                };
                TirExpr {
                    ty: block_ty,
                    span,
                    kind: TirExprKind::Block {
                        stmts: tir_stmts,
                        tail: tir_tail,
                    },
                }
            }
            Expr::If {
                is_comptime,
                cond,
                then_branch,
                else_branch,
            } => {
                if *is_comptime {
                    return self.check_comptime_if(*cond, *then_branch, *else_branch, None, span);
                }
                let tir_cond = self.check_expr(*cond, self.state.tys.bool);
                if let Some(else_id) = else_branch {
                    let prev_sb = self.structural_body_expr.replace(*then_branch);
                    let tir_then = self.synth_expr(*then_branch);
                    let then_head = self.expand_head(tir_then.ty);
                    self.structural_body_expr = Some(*else_id);
                    let (tir_else, ty) = if matches!(self.state.tys.get(then_head), TyKind::Never) {
                        let te = self.synth_expr(*else_id);
                        let res_ty = self.unify.resolve(&self.state.tys, te.ty);
                        (te, res_ty)
                    } else {
                        let te = self.check_expr(*else_id, tir_then.ty);
                        let res_ty = self.unify.resolve(&self.state.tys, tir_then.ty);
                        (te, res_ty)
                    };
                    self.structural_body_expr = prev_sb;
                    TirExpr {
                        ty,
                        span,
                        kind: TirExprKind::If {
                            cond: Box::new(tir_cond),
                            then_branch: Box::new(tir_then),
                            else_branch: Some(Box::new(tir_else)),
                        },
                    }
                } else {
                    let prev_sb = self.structural_body_expr.replace(*then_branch);
                    let tir_then = self.check_expr(*then_branch, self.state.tys.unit);
                    self.structural_body_expr = prev_sb;
                    TirExpr {
                        ty: self.state.tys.unit,
                        span,
                        kind: TirExprKind::If {
                            cond: Box::new(tir_cond),
                            then_branch: Box::new(tir_then),
                            else_branch: None,
                        },
                    }
                }
            }
            Expr::Match { scrutinee, arms } => self.check_match(*scrutinee, arms, None, span),
            Expr::Closure {
                is_async,
                params,
                ret_ty,
                effects: decl_eff_items,
                body,
            } => {
                let mut param_tys = Vec::with_capacity(params.len());
                let mut tir_params = Vec::with_capacity(params.len());
                for (idx, p) in params.iter().enumerate() {
                    let pty =
                        p.ty.map(|t| self.lower_type_expr(t))
                            .unwrap_or_else(|| self.unify.fresh_var(&mut self.state.tys));
                    if let Some(&lid) = self.rf.closure_param_locals.get(&(expr_id, idx))
                        && let Some(pname) = p.name
                    {
                        self.local_tys.insert(lid, pty);
                        if let Some(p_rabi) = self.fn_abi_from_ty(pty) {
                            self.local_fn_abis.insert(lid, p_rabi);
                        }
                        tir_params.push((lid, pname, pty));
                    }
                    param_tys.push(pty);
                }
                let expected_ret = ret_ty.map(|r_ann| self.lower_type_expr(r_ann));
                let (tir_body, actual_effects) =
                    self.check_closure_body(*is_async, decl_eff_items, *body, expected_ret, span);
                let norm_eff = self.unify.normalize_effect_row(&actual_effects);
                if let EffectTail::Infer(ev) = norm_eff.tail {
                    self.unify.pin_eff_var_with_ctx(ev);
                }
                let closure_abi = self.unify.effect_row_abi(&norm_eff);
                let fn_ty = self.state.tys.alloc(TyKind::Fn {
                    is_async: *is_async,
                    params: param_tys,
                    ret: tir_body.ty,
                    effects: norm_eff,
                });
                TirExpr {
                    ty: fn_ty,
                    span,
                    kind: TirExprKind::Closure {
                        is_async: *is_async,
                        abi: closure_abi,
                        params: tir_params,
                        body: Box::new(tir_body),
                    },
                }
            }
            Expr::Try { .. } => self.check_try(expr_id, None, span),
            Expr::PerformAsk => {
                let rv = self.unify.fresh_row_var(RowKind::Record, fx_index_set());
                self.ambient.ask_capture_vars.push((rv, span));
                self.ambient.performed_ask_span.get_or_insert(span);
                let ty = self.state.tys.alloc(TyKind::Record(RecordRow::open(
                    fx_index_map(),
                    RowTail::Infer(rv),
                )));
                TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::PerformAsk,
                }
            }
            Expr::Provide { .. } => self.check_provide(expr_id, None, span),
            Expr::Throw(inner) => {
                let tir_inner = self.check_throw_expr(*inner, span);
                TirExpr {
                    ty: self.state.tys.never,
                    span,
                    kind: TirExprKind::Throw(Box::new(tir_inner)),
                }
            }
            Expr::Missing => TirExpr {
                ty: self.state.tys.error,
                span,
                kind: TirExprKind::Error,
            },
        }
    }

    fn check_closure_body(
        &mut self,
        is_async: bool,
        decl_eff_items: &[EffectItem],
        body_id: ExprId,
        expected_ret: Option<TyId>,
        span: Span,
    ) -> (TirExpr, EffectRow) {
        let has_explicit_eff = !decl_eff_items.is_empty();
        let decl_effects = if has_explicit_eff {
            self.lower_effects(decl_eff_items, span)
        } else {
            EffectRow::pure()
        };

        let prev_ret = self.current_ret_ty;
        let prev_loop = std::mem::replace(&mut self.loop_depth, 0);
        let mut closure_init_ambient = AmbientEffects::new(
            is_async,
            has_explicit_eff && decl_effects.abi() == EffectAbi::WithCtx,
        );
        if has_explicit_eff && let Some(ask_row) = &decl_effects.ask {
            closure_init_ambient.known_ask_fields = self.unify.normalize_record_row(ask_row).fields;
        } else if !has_explicit_eff {
            closure_init_ambient.known_ask_fields = self.ambient.known_ask_fields.clone();
        }
        let prev_ambient = std::mem::replace(&mut self.ambient, closure_init_ambient);
        let prev_sb = self.structural_body_expr.replace(body_id);
        self.effect_barrier_depth += 1;
        self.push_scc_frame();
        let tir_body = if let Some(r_ty) = expected_ret {
            self.current_ret_ty = Some(r_ty);
            self.check_expr(body_id, r_ty)
        } else {
            let inferred_ret = self.unify.fresh_var(&mut self.state.tys);
            self.current_ret_ty = Some(inferred_ret);
            let mut tb = self.synth_expr(body_id);
            let body_head = self.expand_head(tb.ty);
            if !matches!(self.state.tys.get(body_head), TyKind::Never) {
                self.unify(inferred_ret, tb.ty, tb.span);
                let resolved_ret = self.unify.resolve(&self.state.tys, inferred_ret);
                if let Some(target_rabi) = self.fn_abi_from_ty(resolved_ret) {
                    tb = self.adapt_fn_expr(tb, &target_rabi);
                }
                tb.ty = resolved_ret;
            } else {
                let resolved_ret = self.unify.resolve(&self.state.tys, inferred_ret);
                if !matches!(self.state.tys.get(resolved_ret), TyKind::Infer(_)) {
                    tb.ty = resolved_ret;
                }
            }
            tb
        };
        self.pop_and_finalize_scc_frame(span);
        self.effect_barrier_depth -= 1;
        self.structural_body_expr = prev_sb;
        let _ = self.flush_ask_captures(true);
        self.flush_throw_captures(has_explicit_eff);
        let closure_ambient = std::mem::replace(&mut self.ambient, prev_ambient);
        self.loop_depth = prev_loop;
        self.current_ret_ty = prev_ret;

        if has_explicit_eff {
            self.verify_fn_effects(
                &closure_ambient,
                &decl_effects,
                "<closure>",
                span,
                false,
                false,
            );
            (tir_body, decl_effects)
        } else {
            // Unconstrained `Task<T, E>` error type parameters cannot be silently dropped by closures
            for &(tp, tspan) in &closure_ambient.throw_ty_params {
                let tp_name = self
                    .interner
                    .resolve(self.resolved.type_params[tp.0 as usize].name)
                    .to_owned();
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0402,
                        format!(
                            "cannot propagate unconstrained error type parameter `{tp_name}` in closure"
                        ),
                    )
                    .with_primary_label(tspan, "unconstrained `Task` error awaited here"),
                );
            }
            // Synthesize closure's actual EffectRow from its body's ambient effects
            let mut ask_fields = fx_index_map();
            for (k, (v, _)) in closure_ambient.ask_fields {
                ask_fields.insert(k, v);
            }
            let mut ask_tail = RowTail::Closed;
            let mut reported_ask_tail_conflict = false;
            for (t, tspan) in closure_ambient.ask_open_tails {
                if ask_tail == RowTail::Closed {
                    ask_tail = t;
                } else if t != RowTail::Closed && t != ask_tail && !reported_ask_tail_conflict {
                    reported_ask_tail_conflict = true;
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0401,
                            "cannot infer closure `Ask` effect combining multiple distinct polymorphic row tails",
                        )
                        .with_primary_label(tspan, "conflicting polymorphic `Ask` row tail"),
                    );
                }
            }
            let mut throw_cases = fx_index_map();
            for (tag, (p, _)) in closure_ambient.throw_cases {
                throw_cases.insert(tag, p);
            }
            let mut throw_tail = RowTail::Closed;
            let mut reported_throw_tail_conflict = false;
            for (t, tspan) in closure_ambient.throw_open_tails {
                if throw_tail == RowTail::Closed {
                    throw_tail = t;
                } else if t != RowTail::Closed && t != throw_tail && !reported_throw_tail_conflict {
                    reported_throw_tail_conflict = true;
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0402,
                            "cannot infer closure `Throw` effect combining multiple distinct polymorphic row tails",
                        )
                        .with_primary_label(tspan, "conflicting polymorphic `Throw` row tail"),
                    );
                }
            }
            if throw_tail == RowTail::Closed
                && let Some(&(rv, _)) = closure_ambient.throw_capture_vars.first()
            {
                throw_tail = RowTail::Infer(rv);
            }
            // Merge all remaining `throw_capture_vars` into `throw_tail` so none are dropped!
            for &(rv, rspan) in &closure_ambient.throw_capture_vars {
                if throw_tail != RowTail::Infer(rv) {
                    let target_row = self.state.tys.alloc(TyKind::Variant(VariantRow::open(
                        fx_index_map(),
                        throw_tail,
                    )));
                    let cap_row = self.state.tys.alloc(TyKind::Variant(VariantRow::open(
                        fx_index_map(),
                        RowTail::Infer(rv),
                    )));
                    self.unify_in_container(target_row, cap_row, rspan);
                }
            }
            if let RowTail::Infer(rv) = throw_tail {
                for &tag in throw_cases.keys() {
                    self.enforce_row_lacks(
                        rv,
                        tag,
                        span,
                        "inferred closure `Throw` row tail duplicates tag",
                    );
                }
            }
            let mut tail = EffectTail::Closed;
            let mut reported_eff_tail_conflict = false;
            let mut closure_performed_ask = closure_ambient.performed_ask_span;
            for (pt, pspan) in closure_ambient.poly_tails {
                let resolved = self
                    .unify
                    .normalize_effect_row(&EffectRow::new(None, None, pt));
                if let Some(ar) = resolved.ask {
                    closure_performed_ask.get_or_insert(pspan);
                    let rec = self.unify.normalize_record_row(&ar);
                    for (k, v) in rec.fields {
                        if let Some(&prev) = ask_fields.get(&k) {
                            self.unify_in_container(prev, v, pspan);
                        } else {
                            ask_fields.insert(k, v);
                        }
                    }
                    if rec.tail != RowTail::Closed {
                        if ask_tail == RowTail::Closed {
                            ask_tail = rec.tail;
                        } else if rec.tail != ask_tail && !reported_ask_tail_conflict {
                            reported_ask_tail_conflict = true;
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0401,
                                    "cannot infer closure `Ask` effect combining multiple distinct polymorphic row tails",
                                )
                                .with_primary_label(pspan, "conflicting polymorphic `Ask` row tail"),
                            );
                        }
                    }
                }
                if let Some(vr) = resolved.throw {
                    let var = self.unify.normalize_variant_row(&vr);
                    for (tag, p) in var.cases {
                        if let Some(&prev) = throw_cases.get(&tag) {
                            match (prev, p) {
                                (Some(t1), Some(t2)) => self.unify_in_container(t1, t2, pspan),
                                (None, None) => {}
                                _ => {
                                    let tname = self.interner.resolve(tag).to_owned();
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0312,
                                            format!(
                                                "variant tag `#{tname}` thrown with inconsistent payload in closure"
                                            ),
                                        )
                                        .with_primary_label(pspan, "payload mismatch"),
                                    );
                                }
                            }
                        } else {
                            throw_cases.insert(tag, p);
                        }
                    }
                    if var.tail != RowTail::Closed {
                        if throw_tail == RowTail::Closed {
                            throw_tail = var.tail;
                        } else if var.tail != throw_tail && !reported_throw_tail_conflict {
                            reported_throw_tail_conflict = true;
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0402,
                                    "cannot infer closure `Throw` effect combining multiple distinct polymorphic row tails",
                                )
                                .with_primary_label(pspan, "conflicting polymorphic `Throw` row tail"),
                            );
                        }
                    }
                }
                if matches!(resolved.tail, EffectTail::Param(_) | EffectTail::Infer(_)) {
                    if tail == EffectTail::Closed {
                        tail = resolved.tail;
                    } else if resolved.tail != tail && !reported_eff_tail_conflict {
                        reported_eff_tail_conflict = true;
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0401,
                                "cannot infer closure effect combining multiple distinct polymorphic effect tails",
                            )
                            .with_primary_label(pspan, "conflicting polymorphic effect tail"),
                        );
                    }
                }
            }
            if let RowTail::Param(tp) = ask_tail {
                let guaranteed = self.current_param_lacks.get(&tp);
                for &field in ask_fields.keys() {
                    if !guaranteed.is_some_and(|s| s.contains(&field)) {
                        let fname = self.interner.resolve(field).to_owned();
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "polymorphic `Ask` row tail is not guaranteed to lack field `{fname}` in closure"
                                ),
                            )
                            .with_primary_label(span, "missing lacks constraint"),
                        );
                    }
                }
            }
            if let RowTail::Param(tp) = throw_tail {
                let guaranteed = self.current_param_lacks.get(&tp);
                for &tag in throw_cases.keys() {
                    if !guaranteed.is_some_and(|s| s.contains(&tag)) {
                        let tname = self.interner.resolve(tag).to_owned();
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "polymorphic `Throw` row tail is not guaranteed to lack variant tag `#{tname}` in closure"
                                ),
                            )
                            .with_primary_label(span, "missing lacks constraint"),
                        );
                    }
                }
            }
            if let RowTail::Infer(rv) = ask_tail {
                for &field in ask_fields.keys() {
                    self.enforce_row_lacks(
                        rv,
                        field,
                        span,
                        "inferred closure `Ask` row tail duplicates field",
                    );
                }
            }
            if let RowTail::Infer(rv) = throw_tail {
                for &tag in throw_cases.keys() {
                    self.enforce_row_lacks(
                        rv,
                        tag,
                        span,
                        "inferred closure `Throw` row tail duplicates tag",
                    );
                }
            }
            let ask = (!ask_fields.is_empty()
                || ask_tail != RowTail::Closed
                || closure_performed_ask.is_some())
            .then(|| RecordRow::open(ask_fields, ask_tail));
            let throw = (!throw_cases.is_empty() || throw_tail != RowTail::Closed)
                .then(|| VariantRow::open(throw_cases, throw_tail));
            (tir_body, EffectRow::new(ask, throw, tail))
        }
    }

    fn check_provide(&mut self, expr_id: ExprId, expected: Option<TyId>, span: Span) -> TirExpr {
        let Expr::Provide { env, body } = self.hir.exprs[expr_id] else {
            return TirExpr {
                ty: self.state.tys.error,
                span,
                kind: TirExprKind::Error,
            };
        };
        let env_expr = self.synth_expr(env);
        let env_head = self.expand_head(env_expr.ty);
        let (provided_fields, env_tail) = match self.state.tys.get(env_head).clone() {
            TyKind::Record(row) => {
                let flat = self.unify.normalize_record_row(&row);
                (flat.fields, flat.tail)
            }
            TyKind::Error => (fx_index_map(), RowTail::Error),
            _ => {
                let found = self.state.tys.display(env_head, self.interner);
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0300,
                        format!("`provide` requires a record expression, found `{found}`"),
                    )
                    .with_primary_label(env_expr.span, "expected record"),
                );
                (fx_index_map(), RowTail::Error)
            }
        };

        let outer_is_async = self.ambient.is_async_ctx;
        let outer_has_ctx = self.ambient.has_runtime_ctx;
        let mut inner_ambient = AmbientEffects::new(outer_is_async, true);
        inner_ambient.known_ask_fields = self.ambient.known_ask_fields.clone();
        for (&k, &v) in &provided_fields {
            inner_ambient.known_ask_fields.insert(k, v);
        }
        let prev_ambient = std::mem::replace(&mut self.ambient, inner_ambient);
        let prev_sb = self.structural_body_expr.replace(body);
        self.effect_barrier_depth += 1;
        self.push_scc_frame();
        let body_expr = match expected {
            Some(exp) => self.check_expr(body, exp),
            None => self.synth_expr(body),
        };
        self.pop_and_finalize_scc_frame(span);
        self.effect_barrier_depth -= 1;
        self.structural_body_expr = prev_sb;
        let _ = self.flush_ask_captures(true);
        self.flush_throw_captures(false);
        let inner = std::mem::replace(&mut self.ambient, prev_ambient);

        // Re-normalize `env_expr.ty` AFTER checking `body` because `body` may have unified an
        // open inferred `env` row with additional concrete fields (preventing silent shadowing).
        let env_head_after = self.expand_head(env_expr.ty);
        let (provided_fields, env_tail) = match self.state.tys.get(env_head_after).clone() {
            TyKind::Record(row) => {
                let flat = self.unify.normalize_record_row(&row);
                (flat.fields, flat.tail)
            }
            TyKind::Error => (fx_index_map(), RowTail::Error),
            _ => (provided_fields, env_tail),
        };

        // Erase `Ask` fields satisfied by `env`, propagate remaining `Ask` fields & open tails to outer scope
        let mut propagated_ask = false;
        let mut propagated_ask_fields: Vec<(Symbol, Span)> = Vec::new();
        let mut propagated_open_ask = false;
        for (field, (req_ty, req_span)) in inner.ask_fields {
            if let Some(&prov_ty) = provided_fields.get(&field) {
                // `provide` supplies `prov_ty` where body expects `req_ty` (`prov_ty <: req_ty`),
                // stored inside `$ctx` with no ABI adapter.
                self.unify_in_container(req_ty, prov_ty, req_span);
            } else {
                propagated_ask = true;
                propagated_ask_fields.push((field, req_span));
                self.record_ask_field(field, req_ty, req_span);
            }
        }
        for &(tail, tspan) in &inner.ask_open_tails {
            if let RowTail::Param(tp) = tail {
                let guaranteed = self.current_param_lacks.get(&tp);
                for &field in provided_fields.keys() {
                    if !guaranteed.is_some_and(|s| s.contains(&field)) {
                        let fname = self.interner.resolve(field).to_owned();
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "`provide` field `{fname}` may shadow a field in polymorphic `Ask` row tail"
                                ),
                            )
                            .with_primary_label(tspan, "row tail is not guaranteed to lack provided field"),
                        );
                    }
                }
            }
        }
        if !inner.ask_open_tails.is_empty() {
            propagated_ask = true;
            propagated_open_ask = true;
            self.ambient.ask_open_tails.extend(inner.ask_open_tails);
        }
        for (tag, (payload, tspan)) in inner.throw_cases {
            self.record_throw_case(tag, payload, tspan);
        }
        self.ambient.throw_open_tails.extend(inner.throw_open_tails);
        self.ambient
            .throw_capture_vars
            .extend(inner.throw_capture_vars);
        self.ambient.throw_ty_params.extend(inner.throw_ty_params);
        for (pt, pspan) in inner.poly_tails {
            let resolved = self
                .unify
                .normalize_effect_row(&EffectRow::new(None, None, pt));
            if let Some(ar) = resolved.ask {
                let rec = self.unify.normalize_record_row(&ar);
                for (field, req_ty) in rec.fields {
                    if let Some(&prov_ty) = provided_fields.get(&field) {
                        self.unify_in_container(req_ty, prov_ty, pspan);
                    } else {
                        propagated_ask = true;
                        propagated_ask_fields.push((field, pspan));
                        self.record_ask_field(field, req_ty, pspan);
                    }
                }
                match rec.tail {
                    RowTail::Param(tp) => {
                        let guaranteed = self.current_param_lacks.get(&tp);
                        for &field in provided_fields.keys() {
                            if !guaranteed.is_some_and(|s| s.contains(&field)) {
                                let fname = self.interner.resolve(field).to_owned();
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0311,
                                        format!(
                                            "`provide` field `{fname}` may shadow a field in polymorphic `Ask` row tail"
                                        ),
                                    )
                                    .with_primary_label(pspan, "row tail is not guaranteed to lack provided field"),
                                );
                            }
                        }
                        propagated_ask = true;
                        propagated_open_ask = true;
                        self.ambient
                            .ask_open_tails
                            .push((RowTail::Param(tp), pspan));
                    }
                    RowTail::Infer(rv) => {
                        for &field in provided_fields.keys() {
                            self.enforce_row_lacks(
                                rv,
                                field,
                                pspan,
                                "`provide` field may shadow inferred `Ask` row tail field",
                            );
                        }
                        propagated_ask = true;
                        propagated_open_ask = true;
                        self.ambient.ask_capture_vars.push((rv, pspan));
                    }
                    RowTail::Closed | RowTail::Error => {}
                }
            }
            if let Some(vr) = resolved.throw {
                let var = self.unify.normalize_variant_row(&vr);
                for (tag, payload) in var.cases {
                    self.record_throw_case(tag, payload, pspan);
                }
                match var.tail {
                    RowTail::Param(tp) => {
                        self.ambient
                            .throw_open_tails
                            .push((RowTail::Param(tp), pspan));
                    }
                    RowTail::Infer(rv) => {
                        self.ambient.throw_capture_vars.push((rv, pspan));
                    }
                    RowTail::Closed | RowTail::Error => {}
                }
            }
            if matches!(resolved.tail, EffectTail::Param(_) | EffectTail::Infer(_)) {
                if !provided_fields.is_empty() {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0311,
                            "cannot `provide` context fields around an opaque polymorphic effect `..E` that may require conflicting field types",
                        )
                        .with_primary_label(pspan, "opaque polymorphic effect cannot be shadowed by `provide`"),
                    );
                }
                propagated_ask = true;
                propagated_open_ask = true;
                self.ambient.poly_tails.push((resolved.tail, pspan));
            }
        }

        // Guard against an open-row `provide env` silently overwriting outer `Ask` fields (`{ ...$ctx, ...env }`)
        match env_tail {
            RowTail::Param(tp) => {
                let guaranteed = self.current_param_lacks.get(&tp);
                for &(field, fspan) in &propagated_ask_fields {
                    if !guaranteed.is_some_and(|s| s.contains(&field)) {
                        let fname = self.interner.resolve(field).to_owned();
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "`provide` environment has an open row tail that is not guaranteed to lack outer `Ask` field `{fname}`"
                                ),
                            )
                            .with_primary_label(fspan, "outer `Ask` field may be overwritten by open `provide` env"),
                        );
                    }
                }
                if propagated_open_ask {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0311,
                            "cannot use an open-row `provide` environment around a body that propagates polymorphic `Ask` or `..E` effects",
                        )
                        .with_primary_label(env_expr.span, "open `provide` env may conflict with polymorphic `Ask`"),
                    );
                }
            }
            RowTail::Infer(rv) => {
                for &(field, fspan) in &propagated_ask_fields {
                    self.enforce_row_lacks(
                        rv,
                        field,
                        fspan,
                        "`provide` environment may overwrite outer `Ask` field",
                    );
                }
                if propagated_open_ask {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0311,
                            "cannot use an open-row `provide` environment around a body that propagates polymorphic `Ask` or `..E` effects",
                        )
                        .with_primary_label(env_expr.span, "open `provide` env may conflict with polymorphic `Ask`"),
                    );
                }
            }
            RowTail::Closed | RowTail::Error => {}
        }

        let has_outer_ctx = outer_has_ctx || propagated_ask;
        if propagated_ask {
            self.ambient.has_runtime_ctx = true;
        }

        TirExpr {
            ty: body_expr.ty,
            span,
            kind: TirExprKind::Provide {
                env: Box::new(env_expr),
                body: Box::new(body_expr),
                has_outer_ctx,
            },
        }
    }

    fn check_try(&mut self, expr_id: ExprId, expected: Option<TyId>, span: Span) -> TirExpr {
        let Expr::Try {
            body,
            catch_binder,
            arms,
        } = &self.hir.exprs[expr_id]
        else {
            return TirExpr {
                ty: self.state.tys.error,
                span,
                kind: TirExprKind::Error,
            };
        };
        let body_id = *body;
        let catch_sym = *catch_binder;
        let arms_clone = arms.clone();

        let outer_is_async = self.ambient.is_async_ctx;
        let outer_has_ctx = self.ambient.has_runtime_ctx;
        let mut try_ambient = AmbientEffects::new(outer_is_async, outer_has_ctx);
        try_ambient.known_ask_fields = self.ambient.known_ask_fields.clone();
        let prev_ambient = std::mem::replace(&mut self.ambient, try_ambient);
        let prev_sb = self.structural_body_expr.replace(body_id);
        self.effect_barrier_depth += 1;
        self.push_scc_frame();
        let tir_body = match expected {
            Some(exp) => self.check_expr(body_id, exp),
            None => self.synth_expr(body_id),
        };
        self.pop_and_finalize_scc_frame(span);
        self.effect_barrier_depth -= 1;
        self.structural_body_expr = prev_sb;
        let open_asks = self.flush_ask_captures(false);
        self.flush_throw_captures(false);
        let inner = std::mem::replace(&mut self.ambient, prev_ambient);

        // Propagate all `Ask` requirements (and still-open captures) from `try` body to outer scope
        for (field, (req_ty, req_span)) in inner.ask_fields {
            self.record_ask_field(field, req_ty, req_span);
        }
        self.ambient.ask_open_tails.extend(inner.ask_open_tails);
        self.ambient.ask_capture_vars.extend(open_asks);
        if let Some(aspan) = inner.performed_ask_span {
            self.ambient.performed_ask_span.get_or_insert(aspan);
        }
        if inner.has_runtime_ctx {
            self.ambient.has_runtime_ctx = true;
        }

        // Flatten any late-linked `poly_tails` so concrete `Throw` cases/tails are visible here
        let mut inner_throw_cases = inner.throw_cases;
        let mut inner_throw_open_tails = inner.throw_open_tails;
        let mut inner_throw_capture_vars = inner.throw_capture_vars;
        let mut remaining_poly_tails: Vec<(EffectTail, Span)> = Vec::new();
        for (pt, pspan) in inner.poly_tails {
            let resolved = self
                .unify
                .normalize_effect_row(&EffectRow::new(None, None, pt));
            if let Some(ar) = resolved.ask {
                self.ambient.performed_ask_span.get_or_insert(pspan);
                let rec = self.unify.normalize_record_row(&ar);
                for (field, req_ty) in rec.fields {
                    self.record_ask_field(field, req_ty, pspan);
                }
                match rec.tail {
                    RowTail::Param(tp) => {
                        self.ambient
                            .ask_open_tails
                            .push((RowTail::Param(tp), pspan));
                    }
                    RowTail::Infer(rv) => {
                        self.ambient.ask_capture_vars.push((rv, pspan));
                    }
                    RowTail::Closed | RowTail::Error => {}
                }
            }
            if let Some(vr) = resolved.throw {
                let var = self.unify.normalize_variant_row(&vr);
                for (tag, p) in var.cases {
                    if let Some(&(prev, _)) = inner_throw_cases.get(&tag) {
                        match (prev, p) {
                            (Some(t1), Some(t2)) => self.unify_in_container(t1, t2, pspan),
                            (None, None) => {}
                            _ => {
                                let tname = self.interner.resolve(tag).to_owned();
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0312,
                                        format!(
                                            "variant tag `#{tname}` thrown with inconsistent payload in `try` body"
                                        ),
                                    )
                                    .with_primary_label(pspan, "payload mismatch"),
                                );
                            }
                        }
                    } else {
                        inner_throw_cases.insert(tag, (p, pspan));
                    }
                }
                match var.tail {
                    RowTail::Param(tp) => {
                        inner_throw_open_tails.push((RowTail::Param(tp), pspan));
                    }
                    RowTail::Infer(rv) => {
                        inner_throw_capture_vars.push((rv, pspan));
                    }
                    RowTail::Closed | RowTail::Error => {}
                }
            }
            if matches!(resolved.tail, EffectTail::Param(_) | EffectTail::Infer(_)) {
                remaining_poly_tails.push((resolved.tail, pspan));
            }
        }

        let has_opaque_poly_throw =
            !remaining_poly_tails.is_empty() || !inner.throw_ty_params.is_empty();
        let body_has_open_tail = !inner_throw_open_tails.is_empty()
            || !inner_throw_capture_vars.is_empty()
            || has_opaque_poly_throw;
        self.ambient
            .poly_tails
            .extend(remaining_poly_tails.iter().copied());

        // Deduplicate rigid polymorphic `Throw` row tails (`..R1`, `..R2`, ...)
        let mut distinct_rigid_tails: Vec<(TypeParamId, Span)> = Vec::new();
        for &(tail, tspan) in &inner_throw_open_tails {
            if let RowTail::Param(tp) = tail
                && !distinct_rigid_tails.iter().any(|&(prev, _)| prev == tp)
            {
                distinct_rigid_tails.push((tp, tspan));
            }
        }

        let inspects_error = catch_sym.is_some()
            || arms_clone
                .iter()
                .any(|arm| !matches!(self.hir.pats[arm.pat], Pat::Wildcard));
        let mut invalid_inspect = false;
        if inspects_error {
            if has_opaque_poly_throw {
                invalid_inspect = true;
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0402,
                        "cannot inspect or narrow errors from polymorphic effect `..E` or unconstrained `Task` error type",
                    )
                    .with_primary_label(span, "opaque polymorphic error cannot be matched or bound")
                    .with_note("use catch-all `catch _ { _ => ... }` to handle opaque polymorphic errors"),
                );
            }
            if distinct_rigid_tails.len() > 1 {
                invalid_inspect = true;
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0311,
                        "cannot merge multiple distinct polymorphic `Throw` row tails in `try ... catch`",
                    )
                    .with_primary_label(span, "multiple distinct open `Throw` row tails")
                    .with_note("use catch-all `catch _ { _ => ... }` or handle each row tail separately"),
                );
            }
            for &(tp, tspan) in &distinct_rigid_tails {
                let guaranteed = self.current_param_lacks.get(&tp);
                for &tag in inner_throw_cases.keys() {
                    if !guaranteed.is_some_and(|s| s.contains(&tag)) {
                        invalid_inspect = true;
                        let tname = self.interner.resolve(tag).to_owned();
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "polymorphic `Throw` row tail is not guaranteed to lack variant tag `#{tname}` in `try ... catch`"
                                ),
                            )
                            .with_primary_label(tspan, "missing lacks constraint for thrown variant"),
                        );
                    }
                }
            }
        }

        let has_extra_open_tail = has_opaque_poly_throw || distinct_rigid_tails.len() > 1;
        // Construct the variant type thrown by `body`
        let mut thrown_cases = fx_index_map();
        for (&tag, &(payload, _)) in &inner_throw_cases {
            thrown_cases.insert(tag, payload);
        }
        let thrown_tail = inner_throw_open_tails.first().map_or_else(
            || {
                inner_throw_capture_vars
                    .first()
                    .map_or(RowTail::Closed, |&(rv, _)| RowTail::Infer(rv))
            },
            |&(t, _)| t,
        );
        // Merge all `throw_capture_vars` into `thrown_tail` (when inspecting/binding errors) so
        // no inferred throw tail is silently dropped by `.first()` or lost on catch-all rethrow!
        if !invalid_inspect && inspects_error {
            for &(rv, rspan) in &inner_throw_capture_vars {
                if thrown_tail != RowTail::Infer(rv) {
                    let target_row = self.state.tys.alloc(TyKind::Variant(VariantRow::open(
                        fx_index_map(),
                        thrown_tail,
                    )));
                    let cap_row = self.state.tys.alloc(TyKind::Variant(VariantRow::open(
                        fx_index_map(),
                        RowTail::Infer(rv),
                    )));
                    self.unify_in_container(target_row, cap_row, rspan);
                }
            }
            if let RowTail::Infer(rv) = thrown_tail {
                for &tag in thrown_cases.keys() {
                    self.enforce_row_lacks(
                        rv,
                        tag,
                        span,
                        "`try ... catch` thrown variant row tail duplicates tag",
                    );
                }
            }
        }
        let thrown_ty = if invalid_inspect {
            self.state.tys.error
        } else if thrown_cases.is_empty() && !body_has_open_tail {
            self.state.tys.never
        } else {
            self.state
                .tys
                .alloc(TyKind::Variant(VariantRow::open(thrown_cases, thrown_tail)))
        };

        let tir_catch_binder = self
            .rf
            .try_catch_locals
            .get(&expr_id)
            .copied()
            .and_then(|lid| {
                self.local_tys.insert(lid, thrown_ty);
                catch_sym.map(|b| (lid, b.sym))
            });

        let mut inferred_res: Option<TyId> = expected.or_else(|| {
            let bhead = self.expand_head(tir_body.ty);
            if matches!(self.state.tys.get(bhead), TyKind::Never) {
                None
            } else {
                Some(tir_body.ty)
            }
        });

        let mut handled_tags: FxIndexSet<Symbol> = fx_index_set();
        let mut has_catch_all = false;
        let mut tir_arms = Vec::with_capacity(arms_clone.len());
        let allow_unknown_tag_pat = !inner_throw_capture_vars.is_empty() && !invalid_inspect;

        for arm in &arms_clone {
            let arm_span = Span::new(self.hir.file, arm.range);

            // E0411: reject catching a variant tag never concretely thrown by `try` body
            // (including inventing concrete tags out of an opaque polymorphic `..V` / `..E` tail).
            let has_impossible_tag = if invalid_inspect {
                false
            } else {
                self.check_try_arm_tags(arm.pat, &inner_throw_cases, allow_unknown_tag_pat)
            };

            let pat_ty = if has_impossible_tag {
                self.state.tys.error
            } else {
                self.compute_row_narrowed_ty(thrown_ty, arm.pat, &handled_tags, has_extra_open_tail)
                    .unwrap_or(thrown_ty)
            };
            let tir_pat = self.bind_pat_ty(arm.pat, pat_ty, true);

            if arm.guard.is_none() {
                if self.is_pat_catch_all(arm.pat) {
                    has_catch_all = true;
                }
                self.record_handled_variant_tags(arm.pat, &mut handled_tags);
            }

            let tir_guard = arm.guard.map(|g| self.check_expr(g, self.state.tys.bool));
            let tir_arm_body = if let Some(target_ty) = inferred_res {
                self.check_expr(arm.body, target_ty)
            } else {
                let ab = self.synth_expr(arm.body);
                let ab_head = self.expand_head(ab.ty);
                if !matches!(self.state.tys.get(ab_head), TyKind::Never) {
                    inferred_res = Some(ab.ty);
                }
                ab
            };

            tir_arms.push(TirMatchArm {
                pat: tir_pat,
                guard: tir_guard,
                body: tir_arm_body,
                span: arm_span,
            });
        }

        // Propagate uncaught errors to outer scope
        let caught_all = if has_catch_all {
            true
        } else {
            let mut all_caught = !body_has_open_tail;
            for (tag, (payload, tspan)) in inner_throw_cases {
                if !handled_tags.contains(&tag) {
                    all_caught = false;
                    self.record_throw_case(tag, payload, tspan);
                }
            }
            self.ambient.throw_open_tails.extend(inner_throw_open_tails);
            self.ambient
                .throw_capture_vars
                .extend(inner_throw_capture_vars);
            self.ambient.throw_ty_params.extend(inner.throw_ty_params);
            all_caught
        };

        let final_res = inferred_res.unwrap_or(tir_body.ty);
        let final_scrut = self.unify.normalize(&mut self.state.tys, thrown_ty);
        TirExpr {
            ty: self.unify.normalize(&mut self.state.tys, final_res),
            span,
            kind: TirExprKind::Try {
                body: Box::new(tir_body),
                catch_binder: tir_catch_binder,
                scrutinee_ty: final_scrut,
                arms: tir_arms,
                caught_all,
            },
        }
    }

    fn check_try_arm_tags(
        &mut self,
        pat_id: PatId,
        thrown_cases: &FxIndexMap<Symbol, (Option<TyId>, Span)>,
        body_has_open_tail: bool,
    ) -> bool {
        if body_has_open_tail {
            return false;
        }
        match &self.hir.pats[pat_id] {
            Pat::Variant { tag, .. } => {
                if !thrown_cases.contains_key(tag) {
                    let pspan = self.hir.source_map.pat_span(pat_id);
                    let tname = self.interner.resolve(*tag).to_owned();
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0411,
                            format!(
                                "catch arm handles variant `#{tname}` which is never thrown by the `try` body"
                            ),
                        )
                        .with_primary_label(pspan, "never thrown in `try` block"),
                    );
                    true
                } else {
                    false
                }
            }
            Pat::Or(alts) => {
                let mut bad = false;
                for &alt in alts {
                    if self.check_try_arm_tags(alt, thrown_cases, body_has_open_tail) {
                        bad = true;
                    }
                }
                bad
            }
            _ => false,
        }
    }

    fn is_pat_catch_all(&self, pat_id: PatId) -> bool {
        match &self.hir.pats[pat_id] {
            Pat::Wildcard | Pat::Ident(_) | Pat::Error => true,
            Pat::Or(alts) => alts.iter().any(|&a| self.is_pat_catch_all(a)),
            _ => false,
        }
    }

    fn check_throw_expr(&mut self, expr_id: ExprId, span: Span) -> TirExpr {
        let inner = self.synth_expr(expr_id);
        let head = self.expand_head(inner.ty);
        let track_infer = !matches!(self.hir.exprs[expr_id], Expr::Variant { .. });
        match self.state.tys.get(head) {
            TyKind::Variant(_) | TyKind::Never | TyKind::Error => {
                self.merge_throw_ty(head, span, track_infer);
            }
            TyKind::Infer(_) => {
                self.merge_throw_ty(head, span, true);
            }
            _ => {
                let found = self.state.tys.display(head, self.interner);
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0300,
                        format!("`throw` requires a variant value, found `{found}`"),
                    )
                    .with_primary_label(inner.span, "expected variant value"),
                );
            }
        }
        inner
    }

    fn is_shorthand_record_candidate(&self, expr_id: ExprId) -> bool {
        self.structural_body_expr != Some(expr_id)
            && matches!(
                &self.hir.exprs[expr_id],
                Expr::Block {
                    stmts,
                    tail: Some(t),
                } if stmts.is_empty()
                    && matches!(&self.hir.exprs[*t], Expr::Path(segs) if segs.len() == 1)
            )
    }

    fn synth_binary(
        &mut self,
        op: BinaryOp,
        lhs_id: ExprId,
        rhs_id: ExprId,
        span: Span,
    ) -> TirExpr {
        let mut eq_anchor_is_rhs: Option<bool> = None;
        let (lhs, rhs) = if matches!(op, BinaryOp::Eq | BinaryOp::Neq) {
            let lhs_cand = self.is_shorthand_record_candidate(lhs_id);
            let rhs_cand = self.is_shorthand_record_candidate(rhs_id);
            if lhs_cand && !rhs_cand {
                let rhs = self.synth_expr(rhs_id);
                let lhs = self.check_expr(lhs_id, rhs.ty);
                eq_anchor_is_rhs = Some(true);
                (lhs, rhs)
            } else if !lhs_cand && rhs_cand {
                let lhs = self.synth_expr(lhs_id);
                let rhs = self.check_expr(rhs_id, lhs.ty);
                eq_anchor_is_rhs = Some(false);
                (lhs, rhs)
            } else {
                (self.synth_expr(lhs_id), self.synth_expr(rhs_id))
            }
        } else {
            (self.synth_expr(lhs_id), self.synth_expr(rhs_id))
        };
        let lty = self.unify.resolve(&self.state.tys, lhs.ty);
        let rty = self.unify.resolve(&self.state.tys, rhs.ty);

        let (resolved_op, out_ty) = match op {
            BinaryOp::And | BinaryOp::Or => {
                self.unify(self.state.tys.bool, lty, lhs.span);
                self.unify(self.state.tys.bool, rty, rhs.span);
                let rop = if op == BinaryOp::And {
                    ResolvedBinOp::BoolAnd
                } else {
                    ResolvedBinOp::BoolOr
                };
                (rop, self.state.tys.bool)
            }
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => {
                self.unify(lty, rty, span);
                let norm = self.expand_head(lty);
                let rop = match (op, self.state.tys.get(norm)) {
                    (BinaryOp::Add, TyKind::Int) => ResolvedBinOp::IntAdd,
                    (BinaryOp::Sub, TyKind::Int) => ResolvedBinOp::IntSub,
                    (BinaryOp::Mul, TyKind::Int) => ResolvedBinOp::IntMul,
                    (BinaryOp::Add, TyKind::Float) => ResolvedBinOp::FloatAdd,
                    (BinaryOp::Sub, TyKind::Float) => ResolvedBinOp::FloatSub,
                    (BinaryOp::Mul, TyKind::Float) => ResolvedBinOp::FloatMul,
                    (BinaryOp::Add, TyKind::BigInt) => ResolvedBinOp::BigIntAdd,
                    (BinaryOp::Sub, TyKind::BigInt) => ResolvedBinOp::BigIntSub,
                    (BinaryOp::Mul, TyKind::BigInt) => ResolvedBinOp::BigIntMul,
                    (_, TyKind::Error) => ResolvedBinOp::IntAdd,
                    (_, TyKind::Infer(_)) => {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0340,
                                "type annotation needed to resolve numeric operator",
                            )
                            .with_primary_label(span, "ambiguous operand type"),
                        );
                        ResolvedBinOp::IntAdd
                    }
                    _ => {
                        let found = self.state.tys.display(norm, self.interner);
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0341,
                                format!("arithmetic operator cannot be applied to `{found}`"),
                            )
                            .with_primary_label(span, "expected `Int`, `Float`, or `BigInt`"),
                        );
                        ResolvedBinOp::IntAdd
                    }
                };
                (rop, norm)
            }
            BinaryOp::Div => {
                self.unify(lty, rty, span);
                let norm = self.expand_head(lty);
                let rop = match self.state.tys.get(norm) {
                    TyKind::Int => ResolvedBinOp::IntDiv,
                    TyKind::Float => ResolvedBinOp::FloatDiv,
                    TyKind::Error => ResolvedBinOp::FloatDiv,
                    TyKind::Infer(_) => {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0340,
                                "type annotation needed to resolve `/` operator",
                            )
                            .with_primary_label(span, "ambiguous operand type"),
                        );
                        ResolvedBinOp::FloatDiv
                    }
                    _ => {
                        let found = self.state.tys.display(norm, self.interner);
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0341,
                                format!("division operator `/` cannot be applied to `{found}`"),
                            )
                            .with_primary_label(span, "expected `Int` or `Float`"),
                        );
                        ResolvedBinOp::FloatDiv
                    }
                };
                (rop, norm)
            }
            BinaryOp::Concat => {
                self.unify(lty, rty, span);
                let norm = self.expand_head(lty);
                let rop = match self.state.tys.get(norm) {
                    TyKind::String => ResolvedBinOp::StrConcat,
                    TyKind::Array(_) => ResolvedBinOp::ArrayConcat,
                    TyKind::Error => ResolvedBinOp::StrConcat,
                    TyKind::Infer(_) => {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0340,
                                "type annotation needed to resolve `++` operator",
                            )
                            .with_primary_label(span, "ambiguous operand type"),
                        );
                        ResolvedBinOp::StrConcat
                    }
                    _ => {
                        let found = self.state.tys.display(norm, self.interner);
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0341,
                                format!(
                                    "operator `++` requires `String` or `Array<T>`, found `{found}`"
                                ),
                            )
                            .with_primary_label(span, "invalid operand for `++`"),
                        );
                        ResolvedBinOp::StrConcat
                    }
                };
                (rop, norm)
            }
            BinaryOp::Lt | BinaryOp::LtEq | BinaryOp::Gt | BinaryOp::GtEq => {
                self.unify(lty, rty, span);
                let norm = self.expand_head(lty);
                match self.state.tys.get(norm) {
                    TyKind::Int
                    | TyKind::Float
                    | TyKind::BigInt
                    | TyKind::String
                    | TyKind::Error => {}
                    TyKind::Infer(_) => {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0340,
                                "type annotation needed to resolve ordering comparison",
                            )
                            .with_primary_label(span, "ambiguous operand type"),
                        );
                    }
                    _ => {
                        let found = self.state.tys.display(norm, self.interner);
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0341,
                                format!("ordering operator cannot be applied to `{found}`"),
                            )
                            .with_primary_label(
                                span,
                                "expected `Int`, `Float`, `BigInt`, or `String`",
                            ),
                        );
                    }
                }
                let rop = match op {
                    BinaryOp::Lt => ResolvedBinOp::Lt,
                    BinaryOp::LtEq => ResolvedBinOp::LtEq,
                    BinaryOp::Gt => ResolvedBinOp::Gt,
                    _ => ResolvedBinOp::GtEq,
                };
                (rop, self.state.tys.bool)
            }
            BinaryOp::Eq | BinaryOp::Neq => {
                if eq_anchor_is_rhs.is_none() {
                    self.unify(lty, rty, span);
                }
                let anchor_ty = match eq_anchor_is_rhs {
                    Some(true) => rty,
                    Some(false) | None => lty,
                };
                let norm = self.expand_head(anchor_ty);
                if matches!(self.state.tys.get(norm), TyKind::Infer(_)) {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0340,
                            "type annotation needed to resolve equality comparison",
                        )
                        .with_primary_label(span, "ambiguous operand type"),
                    );
                } else if !self.is_eq_type(norm) {
                    let found = self.state.tys.display(norm, self.interner);
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0341,
                            format!("type `{found}` does not support equality comparison"),
                        )
                        .with_primary_label(span, "equality not supported"),
                    );
                }
                let is_prim = matches!(
                    self.state.tys.get(norm),
                    TyKind::Unit
                        | TyKind::Bool
                        | TyKind::Int
                        | TyKind::Float
                        | TyKind::BigInt
                        | TyKind::String
                        | TyKind::Error
                );
                let rop = match (op, is_prim) {
                    (BinaryOp::Eq, true) => ResolvedBinOp::PrimEq,
                    (BinaryOp::Neq, true) => ResolvedBinOp::PrimNeq,
                    (BinaryOp::Eq, false) => ResolvedBinOp::StructEq,
                    _ => ResolvedBinOp::StructNeq,
                };
                (rop, self.state.tys.bool)
            }
        };

        TirExpr {
            ty: out_ty,
            span,
            kind: TirExprKind::Binary {
                op: resolved_op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
        }
    }

    fn is_eq_type(&mut self, id: TyId) -> bool {
        let mut seen = fx_index_set();
        self.is_eq_type_inner(id, &mut seen, 0)
    }

    fn is_eq_type_inner(&mut self, id: TyId, seen: &mut FxIndexSet<CanonTy>, depth: u32) -> bool {
        if depth >= 64 {
            return false;
        }
        let id = self.unify.resolve(&self.state.tys, id);
        let Some(key) = self.unify.canonical_ty_exact(&self.state.tys, id, 64) else {
            return false;
        };
        if !seen.insert(key.clone()) {
            // Coinductive: recursive data types (e.g. Json::Value, List<Int>) are Eq if components are Eq
            return true;
        }
        let res = match self.state.tys.get(id).clone() {
            TyKind::Unit
            | TyKind::Never
            | TyKind::Bool
            | TyKind::Int
            | TyKind::Float
            | TyKind::BigInt
            | TyKind::String
            | TyKind::Error => true,
            TyKind::Tuple(elems) => elems
                .into_iter()
                .all(|e| self.is_eq_type_inner(e, seen, depth + 1)),
            TyKind::Array(elem) => self.is_eq_type_inner(elem, seen, depth + 1),
            TyKind::Dict(k, v) => {
                self.is_dict_key_type(k) && self.is_eq_type_inner(v, seen, depth + 1)
            }
            TyKind::Record(row) => {
                let flat = self.unify.normalize_record_row(&row);
                matches!(flat.tail, RowTail::Closed)
                    && flat
                        .fields
                        .values()
                        .all(|&v| self.is_eq_type_inner(v, seen, depth + 1))
            }
            TyKind::Variant(row) => {
                let flat = self.unify.normalize_variant_row(&row);
                matches!(flat.tail, RowTail::Closed)
                    && flat
                        .cases
                        .values()
                        .flatten()
                        .all(|&v| self.is_eq_type_inner(v, seen, depth + 1))
            }
            TyKind::Alias { def_id, args } => {
                if let Some(info) = self.state.tys.alias_defs.get(&def_id).cloned() {
                    let expanded = self
                        .state
                        .tys
                        .substitute(info.target, &info.type_params, &args);
                    self.is_eq_type_inner(expanded, seen, depth + 1)
                } else {
                    false
                }
            }
            TyKind::Opaque { def_id, args } => {
                if let Some(info) = self.state.tys.opaque_defs.get(&def_id).cloned()
                    && self.transparent_scopes.contains(&info.owner)
                {
                    let expanded =
                        self.state
                            .tys
                            .substitute(info.underlying, &info.type_params, &args);
                    self.is_eq_type_inner(expanded, seen, depth + 1)
                } else {
                    false
                }
            }
            TyKind::Fn { .. }
            | TyKind::Task { .. }
            | TyKind::Extern { .. }
            | TyKind::Unknown
            | TyKind::Param(_)
            | TyKind::Infer(_) => false,
        };
        seen.shift_remove(&key);
        res
    }

    fn is_dict_key_type(&mut self, id: TyId) -> bool {
        self.is_dict_key_type_inner(id, 0)
    }

    fn is_dict_key_type_inner(&mut self, id: TyId, depth: u32) -> bool {
        if depth >= 64 {
            return false;
        }
        let id = self.unify.resolve(&self.state.tys, id);
        match self.state.tys.get(id).clone() {
            TyKind::Unit
            | TyKind::Never
            | TyKind::Bool
            | TyKind::Int
            | TyKind::Float
            | TyKind::BigInt
            | TyKind::String
            | TyKind::Error => true,
            TyKind::Alias { def_id, args } => {
                if let Some(info) = self.state.tys.alias_defs.get(&def_id).cloned() {
                    let expanded = self
                        .state
                        .tys
                        .substitute(info.target, &info.type_params, &args);
                    self.is_dict_key_type_inner(expanded, depth + 1)
                } else {
                    false
                }
            }
            TyKind::Opaque { def_id, args } => {
                if let Some(info) = self.state.tys.opaque_defs.get(&def_id).cloned()
                    && self.transparent_scopes.contains(&info.owner)
                {
                    let expanded =
                        self.state
                            .tys
                            .substitute(info.underlying, &info.type_params, &args);
                    self.is_dict_key_type_inner(expanded, depth + 1)
                } else {
                    false
                }
            }
            TyKind::Tuple(_)
            | TyKind::Array(_)
            | TyKind::Dict(_, _)
            | TyKind::Record(_)
            | TyKind::Variant(_)
            | TyKind::Fn { .. }
            | TyKind::Task { .. }
            | TyKind::Extern { .. }
            | TyKind::Unknown
            | TyKind::Param(_)
            | TyKind::Infer(_) => false,
        }
    }

    fn record_dict_key_check_from_builtin(
        &mut self,
        builtin: StdBuiltinFn,
        fn_ty: TyId,
        span: Span,
    ) {
        let key_ty = match (builtin, self.state.tys.get(fn_ty)) {
            (StdBuiltinFn::DictEmpty, TyKind::Fn { ret, .. }) => match self.state.tys.get(*ret) {
                TyKind::Dict(k, _) => Some(*k),
                _ => None,
            },
            (StdBuiltinFn::DictGet | StdBuiltinFn::DictSet, TyKind::Fn { params, .. }) => {
                params.get(1).copied()
            }
            _ => None,
        };
        if let Some(k) = key_ty {
            self.pending_dict_key_checks.push((k, span));
        }
    }

    fn flush_dict_key_checks(&mut self) {
        let checks = std::mem::take(&mut self.pending_dict_key_checks);
        for (key_ty, span) in checks {
            let resolved = self.unify.resolve(&self.state.tys, key_ty);
            if matches!(self.state.tys.get(resolved), TyKind::Infer(_)) {
                continue;
            }
            if !self.is_dict_key_type(resolved) {
                let norm = self.unify.normalize(&mut self.state.tys, resolved);
                let found = self.state.tys.display(norm, self.interner);
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0341,
                        format!("type `{found}` cannot be used as a `Dict` key"),
                    )
                    .with_primary_label(
                        span,
                        "Dict keys must be primitive value types (`Bool`, `Int`, `Float`, `BigInt`, `String`, or `Unit`)",
                    ),
                );
            }
        }
    }

    fn check_module_const_cycles(&mut self, items: &[TirItem]) {
        let order = analyze_module_consts(items);
        for c in order.cyclic_consts {
            let name = self.interner.resolve(c.name).to_owned();
            let span = self
                .resolved
                .defs
                .get(c.def_id.0 as usize)
                .map_or(c.value.span, |d| d.span);
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0501,
                    format!("cyclic `const` initializer detected involving `{name}`"),
                )
                .with_primary_label(span, "cyclic `const` initialization"),
            );
        }
    }

    fn check_stmt(&mut self, stmt_id: StmtId) -> TirStmt {
        match &self.hir.stmts[stmt_id] {
            Stmt::Let {
                is_mut,
                pat,
                ty,
                value,
            } => {
                // Support compile-time-only type bindings such as `let ft = f.ty;` or `let inner = Type::inner(T);`
                if !*is_mut
                    && ty.is_none()
                    && matches!(self.hir.pats[*pat], Pat::Ident(_))
                    && let Some(type_val) = self.try_eval_comptime_type_val(*value)
                {
                    if let Some(&lid) = self.rf.pat_locals.get(pat) {
                        self.comptime_env
                            .locals
                            .insert(lid, ComptimeValue::TypeVal(type_val));
                    }
                    let span = self.hir.source_map.stmt_span(stmt_id);
                    return TirStmt::Expr(TirExpr {
                        ty: self.state.tys.unit,
                        span,
                        kind: TirExprKind::Literal(Literal::Unit),
                    });
                }
                let (val_expr, pat_ty) = if let Some(t) = ty {
                    let exp = self.lower_type_expr(*t);
                    (self.check_expr(*value, exp), exp)
                } else {
                    let v = self.synth_expr(*value);
                    let vty = v.ty;
                    (v, vty)
                };
                let tir_pat = self.bind_pat_ty(*pat, pat_ty, false);
                if let TirPat::Ident(lid, _) = &tir_pat {
                    if let Some(rabi) = self.expr_runtime_abi(&val_expr) {
                        self.local_fn_abis.insert(*lid, rabi);
                    }
                    if !*is_mut && let TirExprKind::Literal(lit) = &val_expr.kind {
                        let cv = match lit {
                            Literal::Unit => ComptimeValue::Unit,
                            Literal::Bool(b) => ComptimeValue::Bool(*b),
                            Literal::Int(n) => ComptimeValue::Int(*n),
                            Literal::Float(f) => ComptimeValue::Float(*f),
                            Literal::BigInt(s) => ComptimeValue::BigInt(s.clone()),
                            Literal::String(s) => ComptimeValue::String(s.clone()),
                        };
                        self.comptime_env.locals.insert(*lid, cv);
                    }
                }
                TirStmt::Let {
                    is_mut: *is_mut,
                    pat: tir_pat,
                    value: val_expr,
                }
            }
            Stmt::Const(c) => {
                let const_span = self.hir.source_map.stmt_span(stmt_id);
                let exp = self.lower_type_expr(c.ty);
                let diag_before = self.state.diagnostics.len();
                let prev_ret = self.current_ret_ty.take();
                let prev_loop = std::mem::replace(&mut self.loop_depth, 0);
                let prev_sb = self.structural_body_expr.take();
                let prev_ambient =
                    std::mem::replace(&mut self.ambient, AmbientEffects::new(false, false));
                let val = self.check_expr(c.value, exp);
                let _ = self.flush_ask_captures(true);
                self.flush_throw_captures(true);
                let const_ambient = std::mem::replace(&mut self.ambient, prev_ambient);
                self.structural_body_expr = prev_sb;
                self.loop_depth = prev_loop;
                self.current_ret_ty = prev_ret;
                let cname = c
                    .name
                    .map_or("<missing>", |n| self.interner.resolve(n))
                    .to_owned();
                self.verify_fn_effects(
                    &const_ambient,
                    &EffectRow::pure(),
                    &cname,
                    const_span,
                    false,
                    false,
                );
                if let Some(&lid) = self.rf.stmt_locals.get(&stmt_id)
                    && let Some(name_sym) = c.name
                {
                    self.local_tys.insert(lid, exp);
                    if !self.in_comptime_fn_def
                        && self.state.diagnostics.len() == diag_before
                        && let Some(cv) = self.try_eval_comptime_expr_silent(c.value, const_span)
                    {
                        self.comptime_env.locals.insert(lid, cv);
                    }
                    TirStmt::Let {
                        is_mut: false,
                        pat: TirPat::Ident(lid, name_sym),
                        value: val,
                    }
                } else {
                    TirStmt::Expr(val)
                }
            }
            Stmt::Assign { value, .. } => {
                if let Some(&lid) = self.rf.assign_targets.get(&stmt_id) {
                    let target_ty = self
                        .local_tys
                        .get(&lid)
                        .copied()
                        .unwrap_or(self.state.tys.error);
                    let val = self.check_expr(*value, target_ty);
                    TirStmt::Assign {
                        target: lid,
                        value: val,
                    }
                } else {
                    let val = self.synth_expr(*value);
                    TirStmt::Expr(val)
                }
            }
            Stmt::For {
                is_comptime,
                pat,
                iter,
                body,
            } => {
                if *is_comptime {
                    let span = self.hir.source_map.stmt_span(stmt_id);
                    return self.check_comptime_for(*pat, *iter, *body, span);
                }
                let elem_ty = self.unify.fresh_var(&mut self.state.tys);
                let arr_ty = self.state.tys.alloc(TyKind::Array(elem_ty));
                let tir_iter = self.check_expr(*iter, arr_ty);
                let resolved_elem = self.unify.normalize(&mut self.state.tys, elem_ty);
                let tir_pat = self.bind_pat_ty(*pat, resolved_elem, false);
                self.loop_depth += 1;
                let tir_body = self.check_expr(*body, self.state.tys.unit);
                self.loop_depth -= 1;
                TirStmt::For {
                    pat: tir_pat,
                    iter: tir_iter,
                    body: tir_body,
                }
            }
            Stmt::While { cond, body } => {
                let tir_cond = self.check_expr(*cond, self.state.tys.bool);
                self.loop_depth += 1;
                let tir_body = self.check_expr(*body, self.state.tys.unit);
                self.loop_depth -= 1;
                TirStmt::While {
                    cond: tir_cond,
                    body: tir_body,
                }
            }
            Stmt::Return(expr) => {
                let span = self.hir.source_map.stmt_span(stmt_id);
                let Some(ret_exp) = self.current_ret_ty else {
                    self.state.diagnostics.push(
                        Diagnostic::error(ErrorCode::E0300, "`return` used outside of a function")
                            .with_primary_label(span, "outside function"),
                    );
                    let tir_expr = expr.map(|e| self.synth_expr(e));
                    return TirStmt::Return(tir_expr);
                };
                let tir_expr = expr.map(|e| self.check_expr(e, ret_exp));
                if tir_expr.is_none() {
                    self.unify(ret_exp, self.state.tys.unit, span);
                }
                TirStmt::Return(tir_expr)
            }
            Stmt::Break => {
                if self.loop_depth == 0 {
                    let span = self.hir.source_map.stmt_span(stmt_id);
                    self.state.diagnostics.push(
                        Diagnostic::error(ErrorCode::E0300, "`break` used outside of a loop")
                            .with_primary_label(span, "outside loop"),
                    );
                }
                TirStmt::Break
            }
            Stmt::Continue => {
                if self.loop_depth == 0 {
                    let span = self.hir.source_map.stmt_span(stmt_id);
                    self.state.diagnostics.push(
                        Diagnostic::error(ErrorCode::E0300, "`continue` used outside of a loop")
                            .with_primary_label(span, "outside loop"),
                    );
                }
                TirStmt::Continue
            }
            Stmt::Expr(e) => TirStmt::Expr(self.synth_expr(*e)),
            Stmt::Throw(e) => {
                let span = self.hir.source_map.stmt_span(stmt_id);
                TirStmt::Throw(self.check_throw_expr(*e, span))
            }
        }
    }

    fn bind_pat_ty(&mut self, pat_id: PatId, ty: TyId, allow_refutable: bool) -> TirPat {
        let span = self.hir.source_map.pat_span(pat_id);
        let ty_head = self.expand_head(ty);
        match &self.hir.pats[pat_id] {
            Pat::Wildcard => TirPat::Wildcard,
            Pat::Ident(sym) => {
                if let Some(&lid) = self.rf.pat_locals.get(&pat_id) {
                    if let Some(&prev_ty) = self.local_tys.get(&lid) {
                        // Same LocalId bound across `|` OR pattern alternatives: unify types!
                        self.unify(prev_ty, ty, span);
                    } else {
                        self.local_tys.insert(lid, ty);
                    }
                    TirPat::Ident(lid, *sym)
                } else {
                    TirPat::Wildcard
                }
            }
            Pat::Literal(lit) => {
                if !allow_refutable && !matches!(lit, Literal::Unit) {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0300,
                            "refutable pattern (literal) is not allowed in `let` / `for` binding",
                        )
                        .with_primary_label(span, "refutable pattern"),
                    );
                }
                let lit_ty = match lit {
                    Literal::Unit => self.state.tys.unit,
                    Literal::Bool(_) => self.state.tys.bool,
                    Literal::Int(_) => self.state.tys.int,
                    Literal::Float(_) => self.state.tys.float,
                    Literal::BigInt(_) => self.state.tys.bigint,
                    Literal::String(_) => self.state.tys.string,
                };
                self.unify(ty, lit_ty, span);
                TirPat::Literal(lit.clone())
            }
            Pat::Variant { tag, payload } => {
                if !allow_refutable {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0300,
                            "refutable pattern (variant) is not allowed in `let` / `for` binding",
                        )
                        .with_primary_label(span, "refutable pattern"),
                    );
                }
                match self.state.tys.get(ty_head).clone() {
                    TyKind::Variant(row) => {
                        let flat = self.unify.normalize_variant_row(&row);
                        if let Some(&case_payload) = flat.cases.get(tag) {
                            let tir_sub = match (case_payload, payload) {
                                (Some(pty), Some(sub_pat)) => {
                                    Some(Box::new(self.bind_pat_ty(*sub_pat, pty, allow_refutable)))
                                }
                                (None, None) => None,
                                (None, Some(sub_pat)) => {
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0312,
                                            format!(
                                                "variant tag `#{}` has no payload",
                                                self.interner.resolve(*tag)
                                            ),
                                        )
                                        .with_primary_label(span, "unexpected payload pattern"),
                                    );
                                    Some(Box::new(self.bind_pat_ty(
                                        *sub_pat,
                                        self.state.tys.error,
                                        allow_refutable,
                                    )))
                                }
                                (Some(_), None) => {
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0312,
                                            format!(
                                                "variant tag `#{}` requires a payload pattern",
                                                self.interner.resolve(*tag)
                                            ),
                                        )
                                        .with_primary_label(span, "missing payload pattern"),
                                    );
                                    None
                                }
                            };
                            TirPat::Variant {
                                tag: *tag,
                                payload: tir_sub,
                            }
                        } else if matches!(flat.tail, RowTail::Infer(_)) {
                            let pty = payload.map(|_| self.unify.fresh_var(&mut self.state.tys));
                            let mut lacks = fx_index_set();
                            lacks.insert(*tag);
                            let rv = self.unify.fresh_row_var(RowKind::Variant, lacks);
                            let mut cases = fx_index_map();
                            cases.insert(*tag, pty);
                            let req = self.state.tys.alloc(TyKind::Variant(VariantRow::open(
                                cases,
                                RowTail::Infer(rv),
                            )));
                            self.unify(ty_head, req, span);
                            let tir_sub = match (pty, payload) {
                                (Some(t), Some(sub)) => {
                                    Some(Box::new(self.bind_pat_ty(*sub, t, allow_refutable)))
                                }
                                _ => None,
                            };
                            TirPat::Variant {
                                tag: *tag,
                                payload: tir_sub,
                            }
                        } else {
                            let found = self.state.tys.display(ty_head, self.interner);
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    format!(
                                        "variant type `{found}` has no case `#{}`",
                                        self.interner.resolve(*tag)
                                    ),
                                )
                                .with_primary_label(span, "unknown variant tag in pattern"),
                            );
                            let tir_sub = payload.map(|sub| {
                                Box::new(self.bind_pat_ty(
                                    sub,
                                    self.state.tys.error,
                                    allow_refutable,
                                ))
                            });
                            TirPat::Variant {
                                tag: *tag,
                                payload: tir_sub,
                            }
                        }
                    }
                    TyKind::Infer(_) => {
                        let pty = payload.map(|_| self.unify.fresh_var(&mut self.state.tys));
                        let mut lacks = fx_index_set();
                        lacks.insert(*tag);
                        let rv = self.unify.fresh_row_var(RowKind::Variant, lacks);
                        let mut cases = fx_index_map();
                        cases.insert(*tag, pty);
                        let req = self
                            .state
                            .tys
                            .alloc(TyKind::Variant(VariantRow::open(cases, RowTail::Infer(rv))));
                        self.unify(ty_head, req, span);
                        let tir_sub = match (pty, payload) {
                            (Some(t), Some(sub)) => {
                                Some(Box::new(self.bind_pat_ty(*sub, t, allow_refutable)))
                            }
                            _ => None,
                        };
                        TirPat::Variant {
                            tag: *tag,
                            payload: tir_sub,
                        }
                    }
                    TyKind::Error => {
                        let tir_sub = payload.map(|sub| {
                            Box::new(self.bind_pat_ty(sub, self.state.tys.error, allow_refutable))
                        });
                        TirPat::Variant {
                            tag: *tag,
                            payload: tir_sub,
                        }
                    }
                    _ => {
                        let found = self.state.tys.display(ty_head, self.interner);
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!("variant pattern cannot match non-variant type `{found}`"),
                            )
                            .with_primary_label(span, "expected variant type"),
                        );
                        TirPat::Wildcard
                    }
                }
            }
            Pat::Tuple(elems) => {
                let elem_tys: Vec<TyId> = match self.state.tys.get(ty_head).clone() {
                    TyKind::Tuple(ts) if ts.len() == elems.len() => ts,
                    TyKind::Infer(_) => {
                        let fresh: Vec<TyId> = (0..elems.len())
                            .map(|_| self.unify.fresh_var(&mut self.state.tys))
                            .collect();
                        let tup = self.state.tys.alloc(TyKind::Tuple(fresh.clone()));
                        self.unify(ty_head, tup, span);
                        fresh
                    }
                    TyKind::Error => vec![self.state.tys.error; elems.len()],
                    _ => {
                        let found = self.state.tys.display(ty_head, self.interner);
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!("expected tuple pattern match against `{found}`"),
                            )
                            .with_primary_label(span, "tuple pattern mismatch"),
                        );
                        vec![self.state.tys.error; elems.len()]
                    }
                };
                let subs = elems
                    .iter()
                    .zip(elem_tys)
                    .map(|(&p, t)| self.bind_pat_ty(p, t, allow_refutable))
                    .collect();
                TirPat::Tuple(subs)
            }
            Pat::Record { fields, has_rest } => {
                let mut req_fields = fx_index_map();
                for &(name, sub_pat) in fields {
                    if req_fields.contains_key(&name) {
                        let sub_span = self.hir.source_map.pat_span(sub_pat);
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "duplicate field `{}` in record pattern",
                                    self.interner.resolve(name)
                                ),
                            )
                            .with_primary_label(sub_span, "duplicate record pattern field"),
                        );
                    } else {
                        let fty = self.unify.fresh_var(&mut self.state.tys);
                        req_fields.insert(name, fty);
                    }
                }
                let tail = if *has_rest {
                    let lacks: FxIndexSet<Symbol> = req_fields.keys().copied().collect();
                    let rv = self.unify.fresh_row_var(RowKind::Record, lacks);
                    RowTail::Infer(rv)
                } else {
                    RowTail::Closed
                };
                let req_rec = self
                    .state
                    .tys
                    .alloc(TyKind::Record(RecordRow::open(req_fields.clone(), tail)));
                self.unify(ty_head, req_rec, span);
                self.resolve_known_ask_captures();

                let mut tir_fields = Vec::with_capacity(fields.len());
                for &(name, sub_pat) in fields {
                    let fty = req_fields
                        .get(&name)
                        .copied()
                        .unwrap_or(self.state.tys.error);
                    let fty_norm = self.unify.normalize(&mut self.state.tys, fty);
                    tir_fields.push((name, self.bind_pat_ty(sub_pat, fty_norm, allow_refutable)));
                }
                TirPat::Record {
                    fields: tir_fields,
                    has_rest: *has_rest,
                }
            }
            Pat::Or(alts) => {
                if !allow_refutable {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0300,
                            "refutable pattern (`|`) is not allowed in `let` / `for` binding",
                        )
                        .with_primary_label(span, "refutable pattern"),
                    );
                }
                let tir_alts = alts
                    .iter()
                    .map(|&a| self.bind_pat_ty(a, ty, allow_refutable))
                    .collect();
                TirPat::Or(tir_alts)
            }
            Pat::Error => TirPat::Wildcard,
        }
    }

    pub(crate) fn std_builtin_ty(&mut self, builtin: StdBuiltinFn) -> TyId {
        match builtin {
            StdBuiltinFn::IntDiv | StdBuiltinFn::IntRem => {
                let ret = self.state.tys.option_of(self.state.tys.int, self.interner);
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![self.state.tys.int, self.state.tys.int],
                    ret,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::StringLen => self.state.tys.alloc(TyKind::Fn {
                is_async: false,
                params: vec![self.state.tys.string],
                ret: self.state.tys.int,
                effects: EffectRow::pure(),
            }),
            StdBuiltinFn::StringContains => self.state.tys.alloc(TyKind::Fn {
                is_async: false,
                params: vec![self.state.tys.string, self.state.tys.string],
                ret: self.state.tys.bool,
                effects: EffectRow::pure(),
            }),
            StdBuiltinFn::ArrayGet => {
                let elem = self.unify.fresh_var(&mut self.state.tys);
                let arr = self.state.tys.alloc(TyKind::Array(elem));
                let ret = self.state.tys.option_of(elem, self.interner);
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![arr, self.state.tys.int],
                    ret,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::ArrayLen => {
                let elem = self.unify.fresh_var(&mut self.state.tys);
                let arr = self.state.tys.alloc(TyKind::Array(elem));
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![arr],
                    ret: self.state.tys.int,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::DictEmpty => {
                let k = self.unify.fresh_var(&mut self.state.tys);
                let v = self.unify.fresh_var(&mut self.state.tys);
                let dict = self.state.tys.alloc(TyKind::Dict(k, v));
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![],
                    ret: dict,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::DictGet => {
                let k = self.unify.fresh_var(&mut self.state.tys);
                let v = self.unify.fresh_var(&mut self.state.tys);
                let dict = self.state.tys.alloc(TyKind::Dict(k, v));
                let ret = self.state.tys.option_of(v, self.interner);
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![dict, k],
                    ret,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::DictSet => {
                let k = self.unify.fresh_var(&mut self.state.tys);
                let v = self.unify.fresh_var(&mut self.state.tys);
                let dict = self.state.tys.alloc(TyKind::Dict(k, v));
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![dict, k, v],
                    ret: dict,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::AsyncAll => {
                let ok = self.unify.fresh_var(&mut self.state.tys);
                let err = self.unify.fresh_var(&mut self.state.tys);
                let task = self.state.tys.alloc(TyKind::Task { ok, err });
                let arr_tasks = self.state.tys.alloc(TyKind::Array(task));
                let arr_ok = self.state.tys.alloc(TyKind::Array(ok));
                let ret = self.state.tys.alloc(TyKind::Task { ok: arr_ok, err });
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![arr_tasks],
                    ret,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::JsonGetStr => {
                let jv = self.state.tys.json_value_ty(self.interner);
                let ret = self
                    .state
                    .tys
                    .option_of(self.state.tys.string, self.interner);
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![jv, self.state.tys.string],
                    ret,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::JsonParseRaw => {
                let jv = self.state.tys.json_value_ty(self.interner);
                let inv_sym = self.interner.intern("InvalidJson");
                let mut cases = fx_index_map();
                cases.insert(inv_sym, None);
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![self.state.tys.string],
                    ret: jv,
                    effects: EffectRow::new(
                        None,
                        Some(VariantRow::closed(cases)),
                        EffectTail::Closed,
                    ),
                })
            }
            StdBuiltinFn::JsonStringifyRaw => {
                let jv = self.state.tys.json_value_ty(self.interner);
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![jv],
                    ret: self.state.tys.string,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::JsonIsSafeInt => self.state.tys.alloc(TyKind::Fn {
                is_async: false,
                params: vec![self.state.tys.float],
                ret: self.state.tys.bool,
                effects: EffectRow::pure(),
            }),
            StdBuiltinFn::JsonDictEntries => {
                let v = self.unify.fresh_var(&mut self.state.tys);
                let dict = self.state.tys.alloc(TyKind::Dict(self.state.tys.string, v));
                let pair = self
                    .state
                    .tys
                    .alloc(TyKind::Tuple(vec![self.state.tys.string, v]));
                let ret = self.state.tys.alloc(TyKind::Array(pair));
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![dict],
                    ret,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::JsonDictFromEntries => {
                let v = self.unify.fresh_var(&mut self.state.tys);
                let pair = self
                    .state
                    .tys
                    .alloc(TyKind::Tuple(vec![self.state.tys.string, v]));
                let arr = self.state.tys.alloc(TyKind::Array(pair));
                let ret = self.state.tys.alloc(TyKind::Dict(self.state.tys.string, v));
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![arr],
                    ret,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::JsonArrPush => {
                let t = self.unify.fresh_var(&mut self.state.tys);
                let arr = self.state.tys.alloc(TyKind::Array(t));
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![arr, t],
                    ret: self.state.tys.unit,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::JsonDictPut => {
                let k = self.unify.fresh_var(&mut self.state.tys);
                let v = self.unify.fresh_var(&mut self.state.tys);
                let dict = self.state.tys.alloc(TyKind::Dict(k, v));
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![dict, k, v],
                    ret: self.state.tys.unit,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::CompileError => self.state.tys.alloc(TyKind::Fn {
                is_async: false,
                params: vec![self.state.tys.string],
                ret: self.state.tys.never,
                effects: EffectRow::pure(),
            }),
            StdBuiltinFn::JsonDecode
            | StdBuiltinFn::JsonEncode
            | StdBuiltinFn::TypeIsRecord
            | StdBuiltinFn::TypeFields
            | StdBuiltinFn::TypeIsVariant
            | StdBuiltinFn::TypeVariants
            | StdBuiltinFn::TypeIsOpaque
            | StdBuiltinFn::TypeIsOption
            | StdBuiltinFn::TypeInner
            | StdBuiltinFn::TypeIsArray
            | StdBuiltinFn::TypeIsTuple
            | StdBuiltinFn::TypeIsDict
            | StdBuiltinFn::TypeIsPrimitive
            | StdBuiltinFn::TypeHasDecl
            | StdBuiltinFn::TypeCallDecl => self.state.tys.error,
        }
    }

    fn enforce_row_lacks(&mut self, rv: RowVarId, label: Symbol, span: Span, reason: &str) {
        match self.unify.add_row_lacks(rv, label) {
            Ok(()) => {}
            Err(RowLacksConflict::AlreadyPresent) => {
                let lname = self.interner.resolve(label).to_owned();
                self.state.diagnostics.push(
                    Diagnostic::error(ErrorCode::E0311, format!("{reason} `{lname}`"))
                        .with_primary_label(span, "row lacks constraint violation"),
                );
            }
            Err(RowLacksConflict::ParamTail(tp)) => {
                let allowed = self
                    .current_param_lacks
                    .get(&tp)
                    .is_some_and(|s| s.contains(&label));
                if !allowed {
                    let lname = self.interner.resolve(label).to_owned();
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0311,
                            format!("{reason} `{lname}`: open row tail is not guaranteed to lack `{lname}`"),
                        )
                        .with_primary_label(span, "missing row lacks constraint"),
                    );
                }
            }
        }
    }

    fn normalize_and_validate_effect_row(&mut self, eff: &EffectRow, span: Span) -> EffectRow {
        let ctx = UnifyCtx {
            interner: self.interner,
            transparent_scopes: &self.transparent_scopes,
            param_lacks: &self.current_param_lacks,
        };
        self.unify.normalize_and_validate_effect_row(
            &mut self.state.tys,
            ctx,
            eff,
            span,
            &mut self.state.diagnostics,
        )
    }

    fn pin_fn_uncommitted_eff_var(&mut self, ty: TyId) {
        let head = self.expand_head(ty);
        if let TyKind::Fn { effects, .. } = self.state.tys.get(head).clone() {
            let norm = self.unify.normalize_effect_row(&effects);
            if norm.ask.is_none()
                && let EffectTail::Infer(ev) = norm.tail
            {
                self.unify.pin_eff_var_with_ctx(ev);
            }
        }
    }

    fn pin_uncommitted_eff_vars_matching_actual(
        &mut self,
        expected_ty: TyId,
        actual: &FnRuntimeAbi,
    ) {
        let head = self.expand_head(expected_ty);
        let TyKind::Fn {
            params,
            ret,
            effects,
            ..
        } = self.state.tys.get(head).clone()
        else {
            return;
        };
        if actual.abi == EffectAbi::WithCtx {
            let norm = self.unify.normalize_effect_row(&effects);
            if norm.ask.is_none()
                && let EffectTail::Infer(ev) = norm.tail
            {
                self.unify.pin_eff_var_with_ctx(ev);
            }
        }
        for (&p_ty, p_abi_opt) in params.iter().zip(&actual.param_abis) {
            if matches!(p_abi_opt, Some((EffectAbi::WithCtx, _))) {
                self.pin_fn_uncommitted_eff_var(p_ty);
            }
        }
        if matches!(actual.ret_abi, Some((EffectAbi::WithCtx, _))) {
            self.pin_fn_uncommitted_eff_var(ret);
        }
    }

    fn async_task_err_ty(&mut self, norm_effects: &EffectRow, span: Span) -> TyId {
        match (&norm_effects.throw, norm_effects.tail) {
            (Some(vrow), eff_tail) => {
                let mut flat = self.unify.normalize_variant_row(vrow);
                match (flat.tail, eff_tail) {
                    (RowTail::Closed, EffectTail::Param(tp)) => {
                        flat.tail = RowTail::Param(tp);
                    }
                    (RowTail::Closed, EffectTail::Infer(ev)) => {
                        if !self.unify.is_eff_var_no_throw(ev) {
                            let lacks: FxIndexSet<Symbol> = flat.cases.keys().copied().collect();
                            let rv = self.unify.fresh_row_var(RowKind::Variant, lacks);
                            self.unify.link_eff_var_throw_row(ev, rv);
                            flat.tail = RowTail::Infer(rv);
                        }
                    }
                    (RowTail::Infer(rv), EffectTail::Param(tp)) => {
                        let r1 = self.state.tys.alloc(TyKind::Variant(VariantRow::open(
                            fx_index_map(),
                            RowTail::Infer(rv),
                        )));
                        let r2 = self.state.tys.alloc(TyKind::Variant(VariantRow::open(
                            fx_index_map(),
                            RowTail::Param(tp),
                        )));
                        self.unify_in_container(r1, r2, span);
                        flat = self.unify.normalize_variant_row(&flat);
                    }
                    (RowTail::Infer(rv), EffectTail::Infer(ev)) => {
                        if !self.unify.is_eff_var_no_throw(ev) {
                            self.unify.link_eff_var_throw_row(ev, rv);
                        }
                    }
                    (RowTail::Param(tp1), EffectTail::Param(tp2)) if tp1 != tp2 => {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0402,
                                "`async` call cannot combine distinct polymorphic `Throw` row tail and `..E` effect tail into a single `Task` error type",
                            )
                            .with_primary_label(span, "conflicting polymorphic `Throw` tails in `Task`"),
                        );
                    }
                    (RowTail::Param(_), EffectTail::Infer(ev)) => {
                        self.unify
                            .enforce_eff_var_no_throw(ev, span, &mut self.state.diagnostics);
                    }
                    _ => {}
                }
                if flat.cases.is_empty() && flat.tail == RowTail::Closed {
                    self.state.tys.never
                } else {
                    self.state.tys.alloc(TyKind::Variant(flat))
                }
            }
            (None, EffectTail::Param(tp)) => self.state.tys.alloc(TyKind::Variant(
                VariantRow::open(fx_index_map(), RowTail::Param(tp)),
            )),
            (None, EffectTail::Infer(ev)) => {
                if self.unify.is_eff_var_no_throw(ev) {
                    self.state.tys.never
                } else {
                    let rv = self.unify.fresh_row_var(RowKind::Variant, fx_index_set());
                    self.unify.link_eff_var_throw_row(ev, rv);
                    self.state.tys.alloc(TyKind::Variant(VariantRow::open(
                        fx_index_map(),
                        RowTail::Infer(rv),
                    )))
                }
            }
            (None, EffectTail::Closed | EffectTail::Error) => self.state.tys.never,
        }
    }

    fn pin_arg_effect_var_for_with_ctx(&mut self, arg_expr: &TirExpr) {
        if matches!(
            arg_expr.kind,
            TirExprKind::DefRef(_)
                | TirExprKind::Closure { .. }
                | TirExprKind::EffectAdapt { .. }
                | TirExprKind::StdBuiltin(_)
        ) {
            return;
        }
        if let TirExprKind::Local(lid) = arg_expr.kind
            && self.local_fn_abis.contains_key(&lid)
        {
            return;
        }
        let head = self.expand_head(arg_expr.ty);
        if let TyKind::Fn { effects, .. } = self.state.tys.get(head).clone() {
            let norm = self.unify.normalize_effect_row(&effects);
            if norm.ask.is_none()
                && let EffectTail::Infer(ev) = norm.tail
            {
                self.unify.pin_eff_var_with_ctx(ev);
            }
        }
    }

    fn finish_call_expr(&mut self, callee_expr: TirExpr, args: &[ExprId], span: Span) -> TirExpr {
        let callee_rabi = self.expr_runtime_abi(&callee_expr);
        let callee_head = self.expand_head(callee_expr.ty);
        match self.state.tys.get(callee_head).clone() {
            TyKind::Fn {
                is_async,
                params,
                ret,
                effects,
            } => {
                let callee_abi = callee_rabi
                    .as_ref()
                    .map_or_else(|| self.unify.effect_row_abi(&effects), |s| s.abi);
                if params.len() != args.len() {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0301,
                            format!(
                                "expected {} argument(s), found {}",
                                params.len(),
                                args.len()
                            ),
                        )
                        .with_primary_label(span, "argument count mismatch"),
                    );
                }
                let mut tir_args = Vec::with_capacity(args.len());
                for (idx, &arg_id) in args.iter().enumerate() {
                    if let Some(&exp_ty) = params.get(idx) {
                        let mut arg_expr = self.check_expr(arg_id, exp_ty);
                        if let Some((req_abi, pcount)) = callee_rabi
                            .as_ref()
                            .and_then(|s| s.param_abis.get(idx).copied().flatten())
                        {
                            // If a non-concrete argument (e.g. unannotated closure parameter) still
                            // carries an unpinned `..?ev` and is passed to a `WithCtx` parameter,
                            // pin `ev` BEFORE adaptation so later outer pinning cannot flip its ABI.
                            if req_abi == EffectAbi::WithCtx {
                                self.pin_arg_effect_var_for_with_ctx(&arg_expr);
                            }
                            let mut target = self.fn_abi_from_ty(exp_ty).unwrap_or(FnRuntimeAbi {
                                is_async: false,
                                abi: req_abi,
                                param_abis: vec![None; pcount],
                                ret_abi: None,
                            });
                            target.abi = req_abi;
                            arg_expr = self.adapt_fn_expr(arg_expr, &target);
                        }
                        tir_args.push(arg_expr);
                    } else {
                        tir_args.push(self.synth_expr(arg_id));
                    }
                }

                // Merge effects AFTER checking arguments so polymorphic HOF `..?e` resolves first!
                let norm_effects = self.normalize_and_validate_effect_row(&effects, span);
                // For `async` calls, `Ask` merges immediately while `Throw` moves into `Task<T, E>`
                self.merge_effect_row_into_ambient(&norm_effects, true, !is_async, span);

                let ret_norm = self.unify.normalize(&mut self.state.tys, ret);
                let call_ty = if is_async {
                    let err_ty = self.async_task_err_ty(&norm_effects, span);
                    self.state.tys.alloc(TyKind::Task {
                        ok: ret_norm,
                        err: err_ty,
                    })
                } else {
                    ret_norm
                };
                let call_expr = TirExpr {
                    ty: call_ty,
                    span,
                    kind: TirExprKind::Call {
                        callee: Box::new(callee_expr),
                        callee_abi,
                        is_async_call: is_async,
                        immediate_await: false,
                        args: tir_args,
                    },
                };
                if !is_async
                    && let Some((actual_ret_abi, r_pcount)) =
                        callee_rabi.as_ref().and_then(|s| s.ret_abi)
                {
                    let call_head = self.expand_head(call_ty);
                    let ret_uncommitted = matches!(
                        self.state.tys.get(call_head).clone(),
                        TyKind::Fn { ref effects, .. }
                            if !self
                                .unify
                                .is_effect_row_abi_committed(&self.unify.normalize_effect_row(effects))
                    );
                    if actual_ret_abi == EffectAbi::WithCtx && ret_uncommitted {
                        self.pin_fn_uncommitted_eff_var(call_ty);
                        call_expr
                    } else if let Some(expected_ret_rabi) = self.fn_abi_from_ty(call_ty)
                        && actual_ret_abi != expected_ret_rabi.abi
                    {
                        TirExpr {
                            ty: call_ty,
                            span,
                            kind: TirExprKind::EffectAdapt {
                                inner: Box::new(call_expr),
                                is_async: expected_ret_rabi.is_async,
                                outer_abi: expected_ret_rabi.abi,
                                inner_abi: actual_ret_abi,
                                param_adapts: vec![FnParamAdapt::Pass; r_pcount],
                                ret_adapt: None,
                            },
                        }
                    } else {
                        call_expr
                    }
                } else {
                    call_expr
                }
            }
            TyKind::Error => TirExpr {
                ty: self.state.tys.error,
                span,
                kind: TirExprKind::Error,
            },
            _ => {
                let found = self.state.tys.display(callee_head, self.interner);
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0300,
                        format!("expected function in call expression, found `{found}`"),
                    )
                    .with_primary_label(callee_expr.span, "not callable"),
                );
                TirExpr {
                    ty: self.state.tys.error,
                    span,
                    kind: TirExprKind::Error,
                }
            }
        }
    }

    pub(crate) fn is_concrete_ty(&mut self, ty: TyId) -> bool {
        let mut seen = fx_index_set();
        self.is_concrete_ty_inner(ty, &mut seen)
    }

    fn is_concrete_ty_inner(&mut self, ty: TyId, seen: &mut FxIndexSet<TyId>) -> bool {
        let r = self.unify.resolve(&self.state.tys, ty);
        if !seen.insert(r) {
            return true;
        }
        let ok = match self.state.tys.get(r).clone() {
            TyKind::Infer(_) | TyKind::Param(_) => false,
            TyKind::Unit
            | TyKind::Never
            | TyKind::Bool
            | TyKind::Int
            | TyKind::Float
            | TyKind::BigInt
            | TyKind::String
            | TyKind::Unknown
            | TyKind::Error => true,
            TyKind::Tuple(xs) => xs.into_iter().all(|x| self.is_concrete_ty_inner(x, seen)),
            TyKind::Array(x) => self.is_concrete_ty_inner(x, seen),
            TyKind::Dict(k, v) => {
                self.is_concrete_ty_inner(k, seen) && self.is_concrete_ty_inner(v, seen)
            }
            TyKind::Task { ok, err } => {
                self.is_concrete_ty_inner(ok, seen) && self.is_concrete_ty_inner(err, seen)
            }
            TyKind::Record(row) => {
                let flat = self.unify.normalize_record_row(&row);
                matches!(flat.tail, RowTail::Closed)
                    && flat
                        .fields
                        .values()
                        .all(|&v| self.is_concrete_ty_inner(v, seen))
            }
            TyKind::Variant(row) => {
                let flat = self.unify.normalize_variant_row(&row);
                matches!(flat.tail, RowTail::Closed)
                    && flat
                        .cases
                        .values()
                        .flatten()
                        .all(|&v| self.is_concrete_ty_inner(v, seen))
            }
            TyKind::Fn {
                params,
                ret,
                effects,
                ..
            } => {
                let eff = self.unify.normalize_effect_row(&effects);
                let ask_ok = eff.ask.as_ref().is_none_or(|r| {
                    let flat = self.unify.normalize_record_row(r);
                    matches!(flat.tail, RowTail::Closed)
                        && flat
                            .fields
                            .values()
                            .all(|&v| self.is_concrete_ty_inner(v, seen))
                });
                let throw_ok = eff.throw.as_ref().is_none_or(|v| {
                    let flat = self.unify.normalize_variant_row(v);
                    matches!(flat.tail, RowTail::Closed)
                        && flat
                            .cases
                            .values()
                            .flatten()
                            .all(|&p| self.is_concrete_ty_inner(p, seen))
                });
                eff.tail == EffectTail::Closed
                    && ask_ok
                    && throw_ok
                    && params
                        .into_iter()
                        .all(|p| self.is_concrete_ty_inner(p, seen))
                    && self.is_concrete_ty_inner(ret, seen)
            }
            TyKind::Opaque { args, .. }
            | TyKind::Extern { args, .. }
            | TyKind::Alias { args, .. } => args.into_iter().all(|a| match a {
                GenericArg::Type(t) => self.is_concrete_ty_inner(t, seen),
                GenericArg::RecordRow(rr) => {
                    matches!(rr.tail, RowTail::Closed)
                        && rr
                            .fields
                            .values()
                            .all(|&v| self.is_concrete_ty_inner(v, seen))
                }
                GenericArg::VariantRow(vr) => {
                    matches!(vr.tail, RowTail::Closed)
                        && vr
                            .cases
                            .values()
                            .flatten()
                            .all(|&v| self.is_concrete_ty_inner(v, seen))
                }
                GenericArg::RowTail(rt) => matches!(rt, RowTail::Closed),
            }),
        };
        seen.shift_remove(&r);
        ok
    }

    fn eval_comptime_expr(&mut self, expr_id: ExprId, call_span: Span) -> Option<ComptimeValue> {
        self.ensure_ctfe_deps_checked_for_expr(expr_id);
        let mut host = ComptimeHost {
            hirs: self.hirs,
            resolved: self.resolved,
            tys: &mut self.state.tys,
            interner: self.interner,
            transparent_scopes: &self.transparent_scopes,
            shorthand_record_exprs: &self.state.shorthand_record_exprs,
            checking_defs: &self.checking_defs,
            diagnostics: &mut self.state.diagnostics,
        };
        self.comptime.eval_expr(
            &mut host,
            self.hir.file,
            expr_id,
            &self.comptime_env,
            call_span,
        )
    }

    fn try_eval_comptime_expr_silent(
        &mut self,
        expr_id: ExprId,
        call_span: Span,
    ) -> Option<ComptimeValue> {
        self.ensure_ctfe_deps_checked_for_expr(expr_id);
        let mut scratch_diags = Vec::new();
        let mut host = ComptimeHost {
            hirs: self.hirs,
            resolved: self.resolved,
            tys: &mut self.state.tys,
            interner: self.interner,
            transparent_scopes: &self.transparent_scopes,
            shorthand_record_exprs: &self.state.shorthand_record_exprs,
            checking_defs: &self.checking_defs,
            diagnostics: &mut scratch_diags,
        };
        let val = self.comptime.eval_expr_speculative(
            &mut host,
            self.hir.file,
            expr_id,
            &self.comptime_env,
            call_span,
        )?;
        scratch_diags.is_empty().then_some(val)
    }

    fn try_eval_comptime_type_val(&mut self, expr_id: ExprId) -> Option<TyId> {
        match &self.hir.exprs[expr_id] {
            Expr::Path(_) => match self.rf.expr_res.get(&expr_id).copied() {
                Some(Res::TypeParam(tp_id)) => self.comptime_env.type_params.get(&tp_id).copied(),
                Some(Res::Local(lid)) => match self.comptime_env.locals.get(&lid) {
                    Some(ComptimeValue::TypeVal(ty)) => Some(*ty),
                    _ => None,
                },
                _ => None,
            },
            Expr::Field { base, field } => {
                if !matches!(self.hir.exprs[*base], Expr::Path(_)) {
                    return None;
                }
                let Some(&Res::Local(lid)) = self.rf.expr_res.get(base) else {
                    return None;
                };
                let fname = self.interner.resolve(*field);
                match (self.comptime_env.locals.get(&lid), fname) {
                    (Some(ComptimeValue::FieldMeta { ty, .. }), "ty") => Some(*ty),
                    (
                        Some(ComptimeValue::VariantMeta {
                            payload_ty: Some(ty),
                            ..
                        }),
                        "payloadTy",
                    ) => Some(*ty),
                    _ => None,
                }
            }
            Expr::Call { callee, args, .. } => {
                if matches!(self.hir.exprs[*callee], Expr::Path(_))
                    && matches!(
                        self.rf.expr_res.get(callee),
                        Some(Res::StdFn(StdBuiltinFn::TypeInner))
                    )
                {
                    if args.len() != 1 {
                        return None;
                    }
                    let span = self.hir.source_map.expr_span(expr_id);
                    let arg0 = args[0];
                    if !self.validate_comptime_type_arg(arg0, span) {
                        return Some(self.state.tys.error);
                    }
                    match self.eval_comptime_expr(expr_id, span) {
                        Some(ComptimeValue::TypeVal(ty)) => Some(ty),
                        _ => Some(self.state.tys.error),
                    }
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn comptime_value_ty(&mut self, val: &ComptimeValue) -> TyId {
        match val {
            ComptimeValue::Unit => self.state.tys.unit,
            ComptimeValue::Bool(_) => self.state.tys.bool,
            ComptimeValue::Int(_) => self.state.tys.int,
            ComptimeValue::Float(_) => self.state.tys.float,
            ComptimeValue::BigInt(_) => self.state.tys.bigint,
            ComptimeValue::String(_) => self.state.tys.string,
            ComptimeValue::Tuple(xs) => {
                let ts = xs.iter().map(|x| self.comptime_value_ty(x)).collect();
                self.state.tys.alloc(TyKind::Tuple(ts))
            }
            ComptimeValue::Array(xs) => {
                let et = if let Some(first) = xs.first() {
                    self.comptime_value_ty(first)
                } else {
                    self.unify.fresh_var(&mut self.state.tys)
                };
                self.state.tys.alloc(TyKind::Array(et))
            }
            ComptimeValue::Record(fields) => {
                let mut map = fx_index_map();
                for (&k, v) in fields {
                    map.insert(k, self.comptime_value_ty(v));
                }
                self.state.tys.alloc(TyKind::Record(RecordRow::closed(map)))
            }
            ComptimeValue::Variant { tag, payload } => {
                let pty = payload.as_deref().map(|p| self.comptime_value_ty(p));
                let mut cases = fx_index_map();
                cases.insert(*tag, pty);
                self.state
                    .tys
                    .alloc(TyKind::Variant(VariantRow::closed(cases)))
            }
            ComptimeValue::Opaque { def_id, .. } => self.state.tys.alloc(TyKind::Opaque {
                def_id: *def_id,
                args: Vec::new(),
            }),
            ComptimeValue::TypeVal(_)
            | ComptimeValue::FieldMeta { .. }
            | ComptimeValue::VariantMeta { .. } => self.state.tys.error,
        }
    }

    /// Expand `Alias` and `Opaque` wrappers to validate the runtime representation shape of a
    /// materialized [`ComptimeValue`] while preserving the outer nominal `ty` on the emitted TIR.
    fn unwrap_ty_for_ctfe(&mut self, mut ty: TyId) -> TyId {
        for _ in 0..64 {
            ty = self.unify.resolve(&self.state.tys, ty);
            match self.state.tys.get(ty).clone() {
                TyKind::Alias { def_id, args } => {
                    if let Some(info) = self.state.tys.alias_defs.get(&def_id).cloned() {
                        ty = self
                            .state
                            .tys
                            .substitute(info.target, &info.type_params, &args);
                    } else {
                        break;
                    }
                }
                TyKind::Opaque { def_id, args } => {
                    if let Some(info) = self.state.tys.opaque_defs.get(&def_id).cloned() {
                        ty = self
                            .state
                            .tys
                            .substitute(info.underlying, &info.type_params, &args);
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        ty
    }

    fn ctfe_value_mismatch_tir(
        &mut self,
        expected_ty: TyId,
        found_desc: &str,
        span: Span,
    ) -> TirExpr {
        let ty_str = self.state.tys.display(expected_ty, self.interner);
        self.state.diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0503,
                format!(
                    "compile-time value ({found_desc}) does not match expected type `{ty_str}`"
                ),
            )
            .with_primary_label(span, "comptime value type mismatch"),
        );
        TirExpr {
            ty: self.state.tys.error,
            span,
            kind: TirExprKind::Error,
        }
    }

    /// Materialize a [`ComptimeValue`] into a constant [`TirExpr`] with strict defense-in-depth
    /// structural verification against `ty` so CTFE can never emit a value whose JS shape
    /// disagrees with its Yuzu type.
    fn comptime_value_to_tir(&mut self, val: ComptimeValue, ty: TyId, span: Span) -> TirExpr {
        if matches!(
            val,
            ComptimeValue::TypeVal(_)
                | ComptimeValue::FieldMeta { .. }
                | ComptimeValue::VariantMeta { .. }
        ) {
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0503,
                    "compile-time reflection metadata cannot be materialized as a runtime value",
                )
                .with_primary_label(span, "comptime-only value"),
            );
            return TirExpr {
                ty: self.state.tys.error,
                span,
                kind: TirExprKind::Error,
            };
        }

        let repr = self.unwrap_ty_for_ctfe(ty);
        let repr_kind = self.state.tys.get(repr).clone();
        if matches!(repr_kind, TyKind::Error) {
            return TirExpr {
                ty: self.state.tys.error,
                span,
                kind: TirExprKind::Error,
            };
        }

        match val {
            ComptimeValue::Unit => match repr_kind {
                TyKind::Unit => TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::Literal(Literal::Unit),
                },
                _ => self.ctfe_value_mismatch_tir(ty, "Unit", span),
            },
            ComptimeValue::Bool(b) => match repr_kind {
                TyKind::Bool => TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::Literal(Literal::Bool(b)),
                },
                _ => self.ctfe_value_mismatch_tir(ty, "Bool", span),
            },
            ComptimeValue::Int(n) => match repr_kind {
                TyKind::Int
                    if (-yuzu_base::MAX_SAFE_INT..=yuzu_base::MAX_SAFE_INT).contains(&n) =>
                {
                    TirExpr {
                        ty,
                        span,
                        kind: TirExprKind::Literal(Literal::Int(n)),
                    }
                }
                TyKind::Int => self.ctfe_value_mismatch_tir(ty, "out-of-range Int", span),
                _ => self.ctfe_value_mismatch_tir(ty, "Int", span),
            },
            ComptimeValue::Float(f) => match repr_kind {
                TyKind::Float => TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::Literal(Literal::Float(f)),
                },
                _ => self.ctfe_value_mismatch_tir(ty, "Float", span),
            },
            ComptimeValue::BigInt(s) => match repr_kind {
                TyKind::BigInt => {
                    let digits = s.strip_prefix('-').unwrap_or(&s);
                    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                        self.ctfe_value_mismatch_tir(ty, "invalid BigInt", span)
                    } else {
                        TirExpr {
                            ty,
                            span,
                            kind: TirExprKind::Literal(Literal::BigInt(s)),
                        }
                    }
                }
                _ => self.ctfe_value_mismatch_tir(ty, "BigInt", span),
            },
            ComptimeValue::String(s) => match repr_kind {
                TyKind::String => TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::Literal(Literal::String(s)),
                },
                _ => self.ctfe_value_mismatch_tir(ty, "String", span),
            },
            ComptimeValue::Opaque { def_id, inner } => {
                // Verify outer nominal opaque DefId matches, then unwrap ONE opaque layer
                // and validate `inner` against that layer's underlying type.
                let mut cur = ty;
                for _ in 0..64 {
                    cur = self.unify.resolve(&self.state.tys, cur);
                    if let TyKind::Alias { def_id: aid, args } = self.state.tys.get(cur).clone()
                        && let Some(info) = self.state.tys.alias_defs.get(&aid).cloned()
                    {
                        cur = self
                            .state
                            .tys
                            .substitute(info.target, &info.type_params, &args);
                    } else {
                        break;
                    }
                }
                if let TyKind::Opaque {
                    def_id: exp_id,
                    args,
                } = self.state.tys.get(cur).clone()
                    && exp_id == def_id
                    && let Some(info) = self.state.tys.opaque_defs.get(&def_id).cloned()
                {
                    let inner_ty =
                        self.state
                            .tys
                            .substitute(info.underlying, &info.type_params, &args);
                    let mut inner_tir = self.comptime_value_to_tir(*inner, inner_ty, span);
                    if !matches!(inner_tir.kind, TirExprKind::Error) {
                        inner_tir.ty = ty;
                    }
                    inner_tir
                } else {
                    self.ctfe_value_mismatch_tir(ty, "Opaque", span)
                }
            }
            ComptimeValue::Tuple(xs) => match repr_kind {
                TyKind::Tuple(ts) if ts.len() == xs.len() => {
                    let elems = xs
                        .into_iter()
                        .zip(ts)
                        .map(|(x, t)| self.comptime_value_to_tir(x, t, span))
                        .collect();
                    TirExpr {
                        ty,
                        span,
                        kind: TirExprKind::Tuple(elems),
                    }
                }
                _ => self.ctfe_value_mismatch_tir(ty, "Tuple", span),
            },
            ComptimeValue::Array(xs) => match repr_kind {
                TyKind::Array(elem_ty) => {
                    let elems = xs
                        .into_iter()
                        .map(|x| self.comptime_value_to_tir(x, elem_ty, span))
                        .collect();
                    TirExpr {
                        ty,
                        span,
                        kind: TirExprKind::Array(elems),
                    }
                }
                _ => self.ctfe_value_mismatch_tir(ty, "Array", span),
            },
            ComptimeValue::Record(mut fields) => match repr_kind {
                TyKind::Record(row) => {
                    let flat = self.unify.normalize_record_row(&row);
                    if flat.tail != RowTail::Closed || fields.len() != flat.fields.len() {
                        return self.ctfe_value_mismatch_tir(ty, "Record", span);
                    }
                    let mut tir_fields = Vec::with_capacity(flat.fields.len());
                    for (k, exp_fty) in flat.fields {
                        let Some(v) = fields.shift_remove(&k) else {
                            return self.ctfe_value_mismatch_tir(
                                ty,
                                "Record (missing field)",
                                span,
                            );
                        };
                        tir_fields.push((k, self.comptime_value_to_tir(v, exp_fty, span)));
                    }
                    TirExpr {
                        ty,
                        span,
                        kind: TirExprKind::Record {
                            spread: None,
                            fields: tir_fields,
                        },
                    }
                }
                _ => self.ctfe_value_mismatch_tir(ty, "Record", span),
            },
            ComptimeValue::Variant { tag, payload } => match repr_kind {
                TyKind::Variant(row) => {
                    let flat = self.unify.normalize_variant_row(&row);
                    let Some(&exp_pty) = flat.cases.get(&tag) else {
                        return self.ctfe_value_mismatch_tir(ty, "Variant (unknown tag)", span);
                    };
                    let tir_payload = match (payload, exp_pty) {
                        (Some(p), Some(pty)) => {
                            Some(Box::new(self.comptime_value_to_tir(*p, pty, span)))
                        }
                        (None, None) => None,
                        _ => {
                            return self.ctfe_value_mismatch_tir(
                                ty,
                                "Variant (payload mismatch)",
                                span,
                            );
                        }
                    };
                    TirExpr {
                        ty,
                        span,
                        kind: TirExprKind::Variant {
                            tag,
                            payload: tir_payload,
                        },
                    }
                }
                _ => self.ctfe_value_mismatch_tir(ty, "Variant", span),
            },
            ComptimeValue::TypeVal(_)
            | ComptimeValue::FieldMeta { .. }
            | ComptimeValue::VariantMeta { .. } => {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0503,
                        "compile-time reflection metadata cannot be materialized as a runtime value",
                    )
                    .with_primary_label(span, "comptime-only value"),
                );
                TirExpr {
                    ty: self.state.tys.error,
                    span,
                    kind: TirExprKind::Error,
                }
            }
        }
    }

    /// Validate that `expr_id` is a statically safe compile-time `type` expression so untyped
    /// runtime conditionals or arbitrary expressions cannot smuggle opaque-boundary violations
    /// into CTFE through `Type::*` reflection builtins.
    fn validate_comptime_type_arg(&mut self, expr_id: ExprId, call_span: Span) -> bool {
        let expr_span = self.hir.source_map.expr_span(expr_id);
        match &self.hir.exprs[expr_id] {
            Expr::Path(_) => match self.rf.expr_res.get(&expr_id).copied() {
                Some(Res::TypeParam(_) | Res::Local(_)) => true,
                _ => {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0510,
                            "expected compile-time `type` argument (type parameter, type local, or `Type::inner(...)`)",
                        )
                        .with_primary_label(expr_span, "expected compile-time `type`"),
                    );
                    false
                }
            },
            Expr::Field { base, .. } => {
                if matches!(self.hir.exprs[*base], Expr::Path(_))
                    && matches!(self.rf.expr_res.get(base), Some(Res::Local(_)))
                {
                    true
                } else {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0510,
                            "expected compile-time `type` metadata field (`f.ty` or `v.payloadTy`)",
                        )
                        .with_primary_label(expr_span, "expected compile-time `type`"),
                    );
                    false
                }
            }
            Expr::Call { callee, args, .. } => {
                if matches!(self.hir.exprs[*callee], Expr::Path(_))
                    && matches!(
                        self.rf.expr_res.get(callee),
                        Some(Res::StdFn(StdBuiltinFn::TypeInner))
                    )
                {
                    if args.len() != 1 {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0301,
                                format!("`Type::inner` expects 1 argument, found {}", args.len()),
                            )
                            .with_primary_label(expr_span, "argument count mismatch"),
                        );
                        return false;
                    }
                    let inner_arg = args[0];
                    self.validate_comptime_type_arg(inner_arg, call_span)
                } else {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0510,
                            "expected compile-time `type` argument (type parameter, `f.ty`, `v.payloadTy`, or `Type::inner(...)`)",
                        )
                        .with_primary_label(expr_span, "expected compile-time `type`"),
                    );
                    false
                }
            }
            Expr::Block {
                stmts,
                tail: Some(t),
            } if stmts.is_empty() => {
                let t = *t;
                self.validate_comptime_type_arg(t, call_span)
            }
            Expr::If {
                is_comptime: true,
                cond,
                then_branch,
                else_branch,
            } => {
                let cond_id = *cond;
                let then_id = *then_branch;
                let else_id = *else_branch;
                let Some(take_then) = self.eval_typed_comptime_bool(cond_id, call_span) else {
                    return false;
                };
                if take_then {
                    self.validate_comptime_type_arg(then_id, call_span)
                } else if let Some(eb) = else_id {
                    self.validate_comptime_type_arg(eb, call_span)
                } else {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0510,
                            "`comptime if` in type-argument position requires an `else` branch",
                        )
                        .with_primary_label(expr_span, "missing `else` branch"),
                    );
                    false
                }
            }
            _ => {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0510,
                        "expected compile-time `type` argument (type parameter, `f.ty`, `v.payloadTy`, or `Type::inner(...)`)",
                    )
                    .with_primary_label(expr_span, "expected compile-time `type`"),
                );
                false
            }
        }
    }

    /// Statically typecheck a compile-time expression against `expected` in an isolated pure
    /// context (without eagerly invoking CTFE `comptime fn`s or polluting enclosing ambient effects).
    /// Returns `Some(tir)` if zero new diagnostics were emitted, or `None` if static checking failed.
    fn check_pure_comptime_expr(
        &mut self,
        expr_id: ExprId,
        expected: TyId,
        context: &str,
    ) -> Option<TirExpr> {
        let expr_span = self.hir.source_map.expr_span(expr_id);
        let diag_before = self.state.diagnostics.len();
        let prev_ambient = std::mem::replace(&mut self.ambient, AmbientEffects::new(false, false));
        let prev_in_comptime = std::mem::replace(&mut self.in_comptime_fn_def, true);
        let prev_loop = std::mem::replace(&mut self.loop_depth, 0);
        let prev_ret = self.current_ret_ty.take();
        let prev_sb = self.structural_body_expr.take();

        let tir = self.check_expr(expr_id, expected);

        self.structural_body_expr = prev_sb;
        self.current_ret_ty = prev_ret;
        self.loop_depth = prev_loop;
        self.in_comptime_fn_def = prev_in_comptime;
        let _ = self.flush_ask_captures(true);
        self.flush_throw_captures(true);
        let cond_ambient = std::mem::replace(&mut self.ambient, prev_ambient);
        self.verify_fn_effects(
            &cond_ambient,
            &EffectRow::pure(),
            context,
            expr_span,
            false,
            false,
        );

        if self.state.diagnostics.len() > diag_before {
            None
        } else {
            Some(tir)
        }
    }

    /// Statically typecheck and evaluate a `comptime if` condition to a compile-time `bool`,
    /// preserving short-circuit semantics for `&&` / `||` (e.g. `Type::isArray(T) && ...`)
    /// while strictly enforcing opaque boundaries, type soundness, purity, and 1-field shorthand
    /// `{ x }` record disambiguation before CTFE evaluation.
    fn eval_typed_comptime_bool(&mut self, expr_id: ExprId, call_span: Span) -> Option<bool> {
        let expr_span = self.hir.source_map.expr_span(expr_id);
        match &self.hir.exprs[expr_id] {
            Expr::Binary {
                op: BinaryOp::And,
                lhs,
                rhs,
            } => {
                let lhs_id = *lhs;
                let rhs_id = *rhs;
                let lv = self.eval_typed_comptime_bool(lhs_id, call_span)?;
                if !lv {
                    return Some(false);
                }
                self.eval_typed_comptime_bool(rhs_id, call_span)
            }
            Expr::Binary {
                op: BinaryOp::Or,
                lhs,
                rhs,
            } => {
                let lhs_id = *lhs;
                let rhs_id = *rhs;
                let lv = self.eval_typed_comptime_bool(lhs_id, call_span)?;
                if lv {
                    return Some(true);
                }
                self.eval_typed_comptime_bool(rhs_id, call_span)
            }
            Expr::Unary {
                op: UnaryOp::Not,
                expr,
            } => {
                let inner_id = *expr;
                self.eval_typed_comptime_bool(inner_id, call_span)
                    .map(|b| !b)
            }
            _ => {
                let tir_cond = self.check_pure_comptime_expr(
                    expr_id,
                    self.state.tys.bool,
                    "`comptime if` condition",
                )?;
                if let TirExprKind::Literal(Literal::Bool(b)) = tir_cond.kind {
                    return Some(b);
                }
                let val = self.eval_comptime_expr(expr_id, call_span)?;
                match val {
                    ComptimeValue::Bool(b) => Some(b),
                    _ => {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0503,
                                "`comptime if` condition must evaluate to `Bool` at compile time",
                            )
                            .with_primary_label(expr_span, "expected compile-time `Bool`"),
                        );
                        None
                    }
                }
            }
        }
    }

    fn check_comptime_if(
        &mut self,
        cond: ExprId,
        then_branch: ExprId,
        else_branch: Option<ExprId>,
        expected: Option<TyId>,
        span: Span,
    ) -> TirExpr {
        let Some(take_then) = self.eval_typed_comptime_bool(cond, span) else {
            return TirExpr {
                ty: expected.unwrap_or(self.state.tys.error),
                span,
                kind: TirExprKind::Error,
            };
        };

        // Branch pruning: ONLY check and emit the taken branch!
        if take_then {
            let prev_sb = self.structural_body_expr.replace(then_branch);
            let res = match expected {
                Some(exp) => self.check_expr(then_branch, exp),
                None => self.synth_expr(then_branch),
            };
            self.structural_body_expr = prev_sb;
            res
        } else if let Some(else_id) = else_branch {
            let prev_sb = self.structural_body_expr.replace(else_id);
            let res = match expected {
                Some(exp) => self.check_expr(else_id, exp),
                None => self.synth_expr(else_id),
            };
            self.structural_body_expr = prev_sb;
            res
        } else {
            if let Some(exp) = expected {
                self.unify(exp, self.state.tys.unit, span);
            }
            TirExpr {
                ty: self.state.tys.unit,
                span,
                kind: TirExprKind::Literal(Literal::Unit),
            }
        }
    }

    /// Check if `expr_id` is a direct reflection metadata iterable (`Type::fields(...)` or
    /// `Type::variants(...)`, optionally wrapped in an empty-statement block). Returns:
    /// - `None` if `expr_id` is not a reflection metadata iterable (handle as a normal typed array)
    /// - `Some(Some(elems))` if valid reflection metadata evaluated cleanly
    /// - `Some(None)` if invalid reflection metadata (diagnostic already emitted)
    fn try_eval_comptime_meta_iter(
        &mut self,
        expr_id: ExprId,
        call_span: Span,
    ) -> Option<Option<Vec<ComptimeValue>>> {
        match &self.hir.exprs[expr_id] {
            Expr::Block {
                stmts,
                tail: Some(t),
            } if stmts.is_empty() => {
                let t = *t;
                self.try_eval_comptime_meta_iter(t, call_span)
            }
            Expr::Call { callee, args, .. }
                if matches!(self.hir.exprs[*callee], Expr::Path(_))
                    && matches!(
                        self.rf.expr_res.get(callee),
                        Some(Res::StdFn(
                            StdBuiltinFn::TypeFields | StdBuiltinFn::TypeVariants
                        ))
                    ) =>
            {
                let expr_span = self.hir.source_map.expr_span(expr_id);
                if args.len() != 1 {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0301,
                            format!("expected 1 argument(s), found {}", args.len()),
                        )
                        .with_primary_label(expr_span, "argument count mismatch"),
                    );
                    return Some(None);
                }
                let arg0 = args[0];
                if !self.validate_comptime_type_arg(arg0, call_span) {
                    return Some(None);
                }
                match self.eval_comptime_expr(expr_id, call_span) {
                    Some(ComptimeValue::Array(elems)) => Some(Some(elems)),
                    Some(_) => {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0503,
                                "`comptime for` iterable must evaluate to a compile-time `Array`",
                            )
                            .with_primary_label(expr_span, "expected compile-time `Array`"),
                        );
                        Some(None)
                    }
                    None => Some(None),
                }
            }
            _ => None,
        }
    }

    fn check_comptime_for(
        &mut self,
        pat: PatId,
        iter: ExprId,
        body: ExprId,
        span: Span,
    ) -> TirStmt {
        let (elems, static_elem_ty) =
            if let Some(meta_res) = self.try_eval_comptime_meta_iter(iter, span) {
                let Some(elems) = meta_res else {
                    return TirStmt::Expr(TirExpr {
                        ty: self.state.tys.unit,
                        span,
                        kind: TirExprKind::Error,
                    });
                };
                (elems, self.state.tys.error)
            } else {
                // Statically typecheck non-metadata `iter` as a pure `Array<ElemTy>` BEFORE CTFE
                // so opaque boundaries, type soundness, purity, and nominal element types
                // (e.g. `Secret::T`) are strictly enforced and preserved across loop unrolling.
                let elem_var = self.unify.fresh_var(&mut self.state.tys);
                let expected_arr = self.state.tys.alloc(TyKind::Array(elem_var));
                if self
                    .check_pure_comptime_expr(iter, expected_arr, "`comptime for` iterable")
                    .is_none()
                {
                    return TirStmt::Expr(TirExpr {
                        ty: self.state.tys.unit,
                        span,
                        kind: TirExprKind::Error,
                    });
                }
                let static_elem_ty = self.unify.normalize(&mut self.state.tys, elem_var);

                let Some(val) = self.eval_comptime_expr(iter, span) else {
                    return TirStmt::Expr(TirExpr {
                        ty: self.state.tys.unit,
                        span,
                        kind: TirExprKind::Error,
                    });
                };
                let ComptimeValue::Array(elems) = val else {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0503,
                            "`comptime for` iterable must evaluate to a compile-time `Array`",
                        )
                        .with_primary_label(span, "expected compile-time `Array`"),
                    );
                    return TirStmt::Expr(TirExpr {
                        ty: self.state.tys.unit,
                        span,
                        kind: TirExprKind::Error,
                    });
                };
                (elems, static_elem_ty)
            };

        let mut unrolled = Vec::with_capacity(elems.len());
        for elem in elems {
            let fuel_ok = {
                let mut host = ComptimeHost {
                    hirs: self.hirs,
                    resolved: self.resolved,
                    tys: &mut self.state.tys,
                    interner: self.interner,
                    transparent_scopes: &self.transparent_scopes,
                    shorthand_record_exprs: &self.state.shorthand_record_exprs,
                    checking_defs: &self.checking_defs,
                    diagnostics: &mut self.state.diagnostics,
                };
                self.comptime.consume_fuel_step(&mut host, span)
            };
            if !fuel_ok {
                break;
            }
            let prev_locals = self.comptime_env.locals.clone();
            let prev_local_tys = self.local_tys.clone();
            let prev_local_fn_abis = self.local_fn_abis.clone();
            let synth_start = self.next_synth_local;

            match &self.hir.pats[pat] {
                Pat::Wildcard => {}
                Pat::Ident(_) => {
                    if let Some(&lid) = self.rf.pat_locals.get(&pat) {
                        let elem_ty = if matches!(
                            elem,
                            ComptimeValue::FieldMeta { .. }
                                | ComptimeValue::VariantMeta { .. }
                                | ComptimeValue::TypeVal(_)
                        ) {
                            self.state.tys.error
                        } else {
                            static_elem_ty
                        };
                        self.local_tys.insert(lid, elem_ty);
                        self.comptime_env.locals.insert(lid, elem);
                    }
                }
                _ => {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0503,
                            "`comptime for` pattern must be an identifier or `_`",
                        )
                        .with_primary_label(
                            self.hir.source_map.pat_span(pat),
                            "unsupported pattern",
                        ),
                    );
                }
            }
            let prev_sb = self.structural_body_expr.replace(body);
            let mut iter_body = self.check_expr(body, self.state.tys.unit);
            self.structural_body_expr = prev_sb;
            self.remap_unrolled_tir_locals(&mut iter_body, None);
            unrolled.push(TirStmt::Expr(iter_body));

            // Restore pre-iteration local tables while retaining newly minted synthetic LocalIds
            let mut merged_tys = prev_local_tys;
            for (&lid, &lty) in &self.local_tys {
                if lid.0 >= synth_start {
                    merged_tys.insert(lid, lty);
                }
            }
            self.local_tys = merged_tys;
            self.local_fn_abis = prev_local_fn_abis;
            self.comptime_env.locals = prev_locals;
        }

        TirStmt::Expr(TirExpr {
            ty: self.state.tys.unit,
            span,
            kind: TirExprKind::Block {
                stmts: unrolled,
                tail: None,
            },
        })
    }

    fn eval_comptime_fn_call(
        &mut self,
        def_id: DefId,
        call_expr_id: ExprId,
        type_args: &[TypeArg],
        args: &[ExprId],
        span: Span,
    ) -> TirExpr {
        let has_comptime_type_param =
            self.resolved
                .item_type_params
                .get(&def_id)
                .is_some_and(|tps| {
                    tps.iter().any(|tp| {
                        self.resolved.type_params[tp.0 as usize].kind == TypeParamKind::ComptimeType
                    })
                });
        if has_comptime_type_param {
            return TirExpr {
                ty: self.state.tys.error,
                span,
                kind: TirExprKind::Error,
            };
        }
        let fn_ty = self.instantiate_fn(def_id, Some((call_expr_id, type_args)), span);
        let fn_head = self.expand_head(fn_ty);
        let (param_tys, ret_ty) = match self.state.tys.get(fn_head).clone() {
            TyKind::Fn { params, ret, .. } => (params, ret),
            _ => (Vec::new(), self.state.tys.error),
        };
        if param_tys.len() != args.len() {
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0301,
                    format!(
                        "expected {} argument(s), found {}",
                        param_tys.len(),
                        args.len()
                    ),
                )
                .with_primary_label(span, "argument count mismatch"),
            );
            return TirExpr {
                ty: ret_ty,
                span,
                kind: TirExprKind::Error,
            };
        }

        // Static type-check each argument in an isolated pure context AND evaluate it at compile time
        let mut arg_vals = Vec::with_capacity(args.len());
        let mut all_ok = true;
        for (&arg_id, &exp_ty) in args.iter().zip(&param_tys) {
            let Some(arg_expr) =
                self.check_pure_comptime_expr(arg_id, exp_ty, "`comptime fn` argument")
            else {
                all_ok = false;
                continue;
            };
            if let Some(v) = self.eval_comptime_expr(arg_id, arg_expr.span) {
                arg_vals.push(v);
            } else {
                all_ok = false;
            }
        }
        if !all_ok {
            return TirExpr {
                ty: ret_ty,
                span,
                kind: TirExprKind::Error,
            };
        }

        self.ensure_ctfe_deps_checked_for_def(def_id);

        let eval_res = {
            let mut host = ComptimeHost {
                hirs: self.hirs,
                resolved: self.resolved,
                tys: &mut self.state.tys,
                interner: self.interner,
                transparent_scopes: &self.transparent_scopes,
                shorthand_record_exprs: &self.state.shorthand_record_exprs,
                checking_defs: &self.checking_defs,
                diagnostics: &mut self.state.diagnostics,
            };
            self.comptime
                .eval_comptime_fn(&mut host, def_id, &arg_vals, span)
        };
        let Some(val) = eval_res else {
            return TirExpr {
                ty: ret_ty,
                span,
                kind: TirExprKind::Error,
            };
        };

        let ret_norm = self.unify.normalize(&mut self.state.tys, ret_ty);
        self.comptime_value_to_tir(val, ret_norm, span)
    }

    fn specialize_user_comptime_fn_call(
        &mut self,
        def_id: DefId,
        _call_expr_id: ExprId,
        type_args: &[TypeArg],
        args: &[ExprId],
        span: Span,
    ) -> TirExpr {
        let Some(&(def_file, item_id)) = self.state.comptime_type_fns.get(&def_id) else {
            return TirExpr {
                ty: self.state.tys.error,
                span,
                kind: TirExprKind::Error,
            };
        };
        let tp_ids = self
            .resolved
            .item_type_params
            .get(&def_id)
            .cloned()
            .unwrap_or_default();
        let orig_name = self.resolved.defs[def_id.0 as usize]
            .name
            .display(self.interner)
            .into_owned();

        let mut tp_bindings: FxIndexMap<TypeParamId, TyId> = fx_index_map();
        let mut pre_checked_args: Option<Vec<TirExpr>> = None;

        if type_args.is_empty() && !tp_ids.is_empty() {
            // Argument-driven inference for `fn<comptime T: type>` (e.g. Spec §10 `Http::json(201, { orderId: order.id })`)
            let mut fresh_map: FxIndexMap<TypeParamId, TyId> = fx_index_map();
            for &tp in &tp_ids {
                let fv = self.unify.fresh_var(&mut self.state.tys);
                fresh_map.insert(tp, fv);
            }
            let template_ty = self
                .state
                .def_tys
                .get(&def_id)
                .copied()
                .unwrap_or(self.state.tys.error);
            let inst_ty = self.state.tys.substitute_maps(
                template_ty,
                &fresh_map,
                &fx_index_map(),
                &fx_index_map(),
                &fx_index_map(),
            );
            let inst_head = self.expand_head(inst_ty);
            let inst_params = match self.state.tys.get(inst_head).clone() {
                TyKind::Fn { params, .. } => params,
                _ => Vec::new(),
            };
            let mut synth_args = Vec::with_capacity(args.len());
            for (idx, &arg_id) in args.iter().enumerate() {
                let arg_expr = self.synth_expr(arg_id);
                if let Some(&p_ty) = inst_params.get(idx) {
                    self.unify(p_ty, arg_expr.ty, arg_expr.span);
                }
                synth_args.push(arg_expr);
            }
            pre_checked_args = Some(synth_args);
            for &tp in &tp_ids {
                let resolved_ty = self.unify.normalize(&mut self.state.tys, fresh_map[&tp]);
                tp_bindings.insert(tp, resolved_ty);
            }
        } else {
            if !self.check_type_arg_count(type_args, &orig_name, tp_ids.len(), span) {
                return TirExpr {
                    ty: self.state.tys.error,
                    span,
                    kind: TirExprKind::Error,
                };
            }
            for (idx, &tp) in tp_ids.iter().enumerate() {
                let t = self.require_type_arg(type_args, idx, &orig_name, tp_ids.len(), span);
                let t_norm = self.unify.normalize(&mut self.state.tys, t);
                tp_bindings.insert(tp, t_norm);
            }
        }

        let mut canon_args = Vec::with_capacity(tp_ids.len());
        for &tp in &tp_ids {
            let t_norm = tp_bindings[&tp];
            if !self.is_concrete_ty(t_norm) {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0503,
                        format!(
                            "`{orig_name}` requires concrete compile-time type arguments for specialization"
                        ),
                    )
                    .with_primary_label(span, "unresolved type argument"),
                );
                return TirExpr {
                    ty: self.state.tys.error,
                    span,
                    kind: TirExprKind::Error,
                };
            }
            let Some(c) = self.require_exact_canon_ty(t_norm, span) else {
                return TirExpr {
                    ty: self.state.tys.error,
                    span,
                    kind: TirExprKind::Error,
                };
            };
            canon_args.push(c);
        }

        let key = SpecializeKey::UserFn(self.output_file, def_id, canon_args);
        let reserved = {
            let mut host = ComptimeHost {
                hirs: self.hirs,
                resolved: self.resolved,
                tys: &mut self.state.tys,
                interner: self.interner,
                transparent_scopes: &self.transparent_scopes,
                shorthand_record_exprs: &self.state.shorthand_record_exprs,
                checking_defs: &self.checking_defs,
                diagnostics: &mut self.state.diagnostics,
            };
            self.comptime
                .reserve_specialization(&mut host, key.clone(), span)
        };
        let target_is_async =
            self.state.def_tys.get(&def_id).is_some_and(|&ty| {
                matches!(self.state.tys.get(ty), TyKind::Fn { is_async: true, .. })
            });
        let spec_info = match reserved {
            SpecializeReserve::Hit(hit) => {
                if hit.in_progress && !hit.has_explicit_effects {
                    if target_is_async {
                        return self.emit_spec_e0503(
                            format!(
                                "recursive `async fn<comptime T: type>` `{orig_name}` requires an explicit effect signature"
                            ),
                            "recursive specialized `async` call without explicit effects",
                            Some(
                                "annotate the function with explicit effects (`! { ... }`) so the `Task` error type is known at recursive call sites",
                            ),
                            span,
                        );
                    }
                    let started_barrier = self
                        .spec_barrier_depth
                        .get(&hit.spec_def_id)
                        .copied()
                        .unwrap_or(0);
                    if self.effect_barrier_depth > started_barrier {
                        return self.emit_spec_e0503(
                            format!(
                                "recursive specialization of `{orig_name}` across a closure, `detach`, `try`, or `provide` boundary requires an explicit effect signature"
                            ),
                            "recursive specialized call across effect boundary",
                            Some(
                                "annotate the function with explicit effects (`! { ... }`) or refactor the recursion outside the boundary",
                            ),
                            span,
                        );
                    }
                    self.spec_hit_unfinalized = true;
                }
                hit
            }
            SpecializeReserve::LimitExceeded => {
                return TirExpr {
                    ty: self.state.tys.error,
                    span,
                    kind: TirExprKind::Error,
                };
            }
            SpecializeReserve::Reserved => {
                if !self.enter_specialization(span) {
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                let Some(&target_hir) = self.hirs.get(&def_file) else {
                    self.exit_specialization();
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                };
                let Some(target_rf) = self.resolved.files.get(&def_file) else {
                    self.exit_specialization();
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                };
                let ItemKind::Fn(f) = &target_hir.items[item_id].kind else {
                    self.exit_specialization();
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                };

                let spec_def_id = DefId(self.state.next_spec_def_id);
                self.state.next_spec_def_id += 1;
                let spec_name = self
                    .interner
                    .intern(&format!("$spec_{orig_name}_{}", spec_def_id.0));

                // Heap-box saved checker context (including local_tys/local_fn_abis) and switch into `def_id`'s defining module
                let def_scopes = self.collect_ancestor_scopes(def_id);
                let mut saved = Box::new(SpecSavedCtx {
                    hir: self.hir,
                    rf: self.rf,
                    comptime_env: std::mem::replace(
                        &mut self.comptime_env,
                        ComptimeEnv {
                            locals: fx_index_map(),
                            type_params: tp_bindings,
                        },
                    ),
                    transparent_scopes: std::mem::replace(&mut self.transparent_scopes, def_scopes),
                    param_lacks: std::mem::take(&mut self.current_param_lacks),
                    ret_ty: self.current_ret_ty,
                    loop_depth: std::mem::replace(&mut self.loop_depth, 0),
                    in_comptime_fn_def: std::mem::replace(&mut self.in_comptime_fn_def, false),
                    hit_unfinalized: std::mem::replace(&mut self.spec_hit_unfinalized, false),
                    local_tys: std::mem::take(&mut self.local_tys),
                    local_fn_abis: std::mem::take(&mut self.local_fn_abis),
                    ambient: AmbientEffects::new(false, false),
                    structural_body_expr: None,
                    synth_start: self.next_synth_local,
                    pending_dict_key_checks: std::mem::take(&mut self.pending_dict_key_checks),
                });

                self.hir = target_hir;
                self.rf = target_rf;

                let fn_span = target_hir.source_map.item_span(item_id);
                let param_tys: Vec<TyId> = f
                    .sig
                    .params
                    .iter()
                    .map(|p| self.lower_type_expr(p.ty))
                    .collect();
                let ret_ty = self.lower_type_expr(f.sig.ret_ty);
                let has_explicit_eff = !f.sig.effects.is_empty();
                let decl_effects = if has_explicit_eff {
                    self.lower_effects(&f.sig.effects, fn_span)
                } else {
                    EffectRow::pure()
                };

                // Pre-register Tie-the-knot stub before checking body
                let stub = SpecializedFnInfo {
                    spec_def_id,
                    name: spec_name,
                    params: param_tys.clone(),
                    ret: ret_ty,
                    effects: decl_effects.clone(),
                    abi: decl_effects.abi(),
                    in_progress: true,
                    has_explicit_effects: has_explicit_eff,
                };
                let started_barrier = self
                    .spec_scc_stack
                    .last()
                    .map_or(self.effect_barrier_depth, |&(_, b, _)| b);
                self.spec_barrier_depth.insert(spec_def_id, started_barrier);
                self.comptime.record_specialization(key.clone(), stub);

                let mut param_remap = fx_index_map();
                let mut fresh_params = Vec::with_capacity(f.sig.params.len());
                for (idx, (p, &pty)) in f.sig.params.iter().zip(&param_tys).enumerate() {
                    if let Some(&orig_lid) = target_rf.param_locals.get(&(item_id, idx))
                        && let Some(pname) = p.name
                    {
                        self.local_tys.insert(orig_lid, pty);
                        if let Some(p_rabi) = self.fn_abi_from_ty(pty) {
                            self.local_fn_abis.insert(orig_lid, p_rabi);
                        }
                        let fresh_lid = LocalId(self.next_synth_local);
                        self.next_synth_local += 1;
                        self.local_tys.insert(fresh_lid, pty);
                        param_remap.insert(orig_lid, fresh_lid);
                        fresh_params.push((fresh_lid, pname, pty));
                    }
                }

                self.current_ret_ty = Some(ret_ty);
                let mut fn_init_ambient = AmbientEffects::new(
                    f.kind == FnKind::Async,
                    has_explicit_eff && decl_effects.abi() == EffectAbi::WithCtx,
                );
                if has_explicit_eff && let Some(ask_row) = &decl_effects.ask {
                    fn_init_ambient.known_ask_fields =
                        self.unify.normalize_record_row(ask_row).fields;
                }
                saved.ambient = std::mem::replace(&mut self.ambient, fn_init_ambient);
                saved.structural_body_expr = self.structural_body_expr.replace(f.body);
                let mut body = self.check_expr(f.body, ret_ty);
                self.structural_body_expr = saved.structural_body_expr;
                let _ = self.flush_ask_captures(true);
                self.flush_throw_captures(true);
                self.flush_dict_key_checks();
                let fn_ambient = std::mem::replace(&mut self.ambient, saved.ambient);

                let final_effects = if has_explicit_eff {
                    self.verify_fn_effects(
                        &fn_ambient,
                        &decl_effects,
                        &orig_name,
                        fn_span,
                        false,
                        false,
                    );
                    decl_effects
                } else {
                    self.effect_row_from_ambient(&fn_ambient)
                };
                let final_abi = final_effects.abi();
                self.remap_unrolled_tir_locals(&mut body, Some(&param_remap));
                self.normalize_tir_expr(&mut body);

                // Restore checker context and retain only newly minted synthetic LocalIds
                let mut merged_tys = saved.local_tys;
                for (&lid, &lty) in &self.local_tys {
                    if lid.0 >= saved.synth_start {
                        merged_tys.insert(lid, lty);
                    }
                }
                self.local_tys = merged_tys;
                self.local_fn_abis = saved.local_fn_abis;
                self.hir = saved.hir;
                self.rf = saved.rf;
                self.comptime_env = saved.comptime_env;
                let spec_transparent_scopes: Vec<ScopeOwner> =
                    self.transparent_scopes.iter().copied().collect();
                self.transparent_scopes = saved.transparent_scopes;
                self.current_param_lacks = saved.param_lacks;
                self.current_ret_ty = saved.ret_ty;
                self.loop_depth = saved.loop_depth;
                self.in_comptime_fn_def = saved.in_comptime_fn_def;
                self.pending_dict_key_checks = saved.pending_dict_key_checks;

                let norm_params: Vec<TyId> = param_tys
                    .into_iter()
                    .map(|p| self.unify.normalize(&mut self.state.tys, p))
                    .collect();
                let norm_ret = self.unify.normalize(&mut self.state.tys, ret_ty);
                let info = SpecializedFnInfo {
                    spec_def_id,
                    name: spec_name,
                    params: norm_params,
                    ret: norm_ret,
                    effects: final_effects,
                    abi: final_abi,
                    // Keep `in_progress: true` until `finalize_scc_group` actually runs at the
                    // SCC frame root so mutually-recursive members cannot leak unfinalized effects
                    // across closure/`detach`/`try`/`provide` barriers.
                    in_progress: true,
                    has_explicit_effects: has_explicit_eff,
                };
                let fn_idx = self.specialized_fns.len();
                self.specialized_fns.push(TirFn {
                    def_id: spec_def_id,
                    name: spec_name,
                    visibility: Visibility::Private,
                    is_async: f.kind == FnKind::Async,
                    abi: final_abi,
                    params: fresh_params,
                    ret_ty: norm_ret,
                    body,
                    transparent_scopes: spec_transparent_scopes,
                });
                self.comptime
                    .record_specialization(key.clone(), info.clone());
                self.record_completed_in_scc(key.clone(), spec_def_id, fn_idx);
                self.exit_specialization();
                self.finalize_scc_if_root(span);
                let body_hit_unfinalized = self.spec_hit_unfinalized;
                let final_cached = self.comptime.get_specialization(&key).unwrap_or(info);
                self.spec_hit_unfinalized =
                    saved.hit_unfinalized || (final_cached.in_progress && body_hit_unfinalized);
                if target_is_async
                    && !has_explicit_eff
                    && final_cached.in_progress
                    && body_hit_unfinalized
                {
                    return self.emit_spec_e0503(
                        format!(
                            "mutually recursive `async fn<comptime T: type>` `{orig_name}` requires an explicit effect signature"
                        ),
                        "mutually recursive specialized `async` call without explicit effects",
                        Some(
                            "annotate the function with explicit effects (`! { ... }`) so the `Task` error type is known at call sites",
                        ),
                        span,
                    );
                }
                final_cached
            }
        };

        let is_async =
            self.state.def_tys.get(&def_id).is_some_and(|&ty| {
                matches!(self.state.tys.get(ty), TyKind::Fn { is_async: true, .. })
            });
        let spec_fn_ty = self.state.tys.alloc(TyKind::Fn {
            is_async,
            params: spec_info.params.clone(),
            ret: spec_info.ret,
            effects: spec_info.effects.clone(),
        });
        let callee_expr = TirExpr {
            ty: spec_fn_ty,
            span,
            kind: TirExprKind::DefRef(spec_info.spec_def_id),
        };
        if let Some(mut tir_args) = pre_checked_args {
            if spec_info.params.len() != tir_args.len() {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0301,
                        format!(
                            "expected {} argument(s), found {}",
                            spec_info.params.len(),
                            tir_args.len()
                        ),
                    )
                    .with_primary_label(span, "argument count mismatch"),
                );
            }
            for (arg_expr, &exp_ty) in tir_args.iter_mut().zip(&spec_info.params) {
                self.unify(exp_ty, arg_expr.ty, arg_expr.span);
                if let Some(target_rabi) = self.fn_abi_from_ty(exp_ty) {
                    let placeholder = TirExpr {
                        ty: arg_expr.ty,
                        span: arg_expr.span,
                        kind: TirExprKind::Error,
                    };
                    let moved = std::mem::replace(arg_expr, placeholder);
                    *arg_expr = self.adapt_fn_expr(moved, &target_rabi);
                }
            }
            let norm_effects = self.normalize_and_validate_effect_row(&spec_info.effects, span);
            self.merge_effect_row_into_ambient(&norm_effects, true, !is_async, span);
            let ret_norm = self.unify.normalize(&mut self.state.tys, spec_info.ret);
            let call_ty = if is_async {
                let err_ty = self.async_task_err_ty(&norm_effects, span);
                self.state.tys.alloc(TyKind::Task {
                    ok: ret_norm,
                    err: err_ty,
                })
            } else {
                ret_norm
            };
            TirExpr {
                ty: call_ty,
                span,
                kind: TirExprKind::Call {
                    callee: Box::new(callee_expr),
                    callee_abi: spec_info.abi,
                    is_async_call: is_async,
                    immediate_await: false,
                    args: tir_args,
                },
            }
        } else {
            self.finish_call_expr(callee_expr, args, span)
        }
    }

    fn collect_ancestor_scopes(&self, def_id: DefId) -> FxIndexSet<ScopeOwner> {
        let mut scopes = fx_index_set();
        let def_info = &self.resolved.defs[def_id.0 as usize];
        scopes.insert(ScopeOwner::File(def_info.file));
        let mut cur = def_info.owner;
        for _ in 0..64 {
            scopes.insert(cur);
            match cur {
                ScopeOwner::File(_) => break,
                ScopeOwner::InlineMod(mod_def) => {
                    cur = self.resolved.defs[mod_def.0 as usize].owner;
                }
            }
        }
        scopes
    }

    pub(crate) fn require_exact_canon_ty(&mut self, ty: TyId, span: Span) -> Option<CanonTy> {
        if let Some(canon) = self.unify.canonical_ty_exact(&self.state.tys, ty, 64) {
            Some(canon)
        } else {
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0504,
                    "type structural depth limit exceeded during comptime specialization",
                )
                .with_primary_label(span, "type too deeply nested for specialization"),
            );
            None
        }
    }

    pub(crate) fn enter_specialization(&mut self, span: Span) -> bool {
        const MAX_SPEC_DEPTH: u32 = 32;
        if self.spec_depth >= MAX_SPEC_DEPTH {
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0504,
                    format!(
                        "comptime specialization recursion depth limit ({MAX_SPEC_DEPTH}) exceeded (possible infinite generic expansion)"
                    ),
                )
                .with_primary_label(span, "specialization recursion limit exceeded"),
            );
            return false;
        }
        self.spec_depth += 1;
        true
    }

    pub(crate) fn exit_specialization(&mut self) {
        self.spec_depth = self.spec_depth.saturating_sub(1);
    }

    #[inline(never)]
    fn synth_comptime_builtin_call(
        &mut self,
        expr_id: ExprId,
        builtin: StdBuiltinFn,
        args: &[ExprId],
        span: Span,
    ) -> TirExpr {
        match builtin {
            StdBuiltinFn::CompileError => {
                if self.in_comptime_fn_def {
                    // Inside a `comptime fn` definition, statically typecheck the message
                    // argument without triggering `E0502` until the function is invoked.
                    if args.len() != 1 {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0301,
                                format!(
                                    "`Compile::error` expects 1 argument, found {}",
                                    args.len()
                                ),
                            )
                            .with_primary_label(span, "argument count mismatch"),
                        );
                    } else {
                        let _ = self.check_expr(args[0], self.state.tys.string);
                    }
                    return TirExpr {
                        ty: self.state.tys.never,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                if args.len() != 1 {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0301,
                            format!("`Compile::error` expects 1 argument, found {}", args.len()),
                        )
                        .with_primary_label(span, "argument count mismatch"),
                    );
                    return TirExpr {
                        ty: self.state.tys.never,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                let arg0 = args[0];
                if self
                    .check_pure_comptime_expr(
                        arg0,
                        self.state.tys.string,
                        "`Compile::error` message",
                    )
                    .is_none()
                {
                    return TirExpr {
                        ty: self.state.tys.never,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                let msg = match self.eval_comptime_expr(arg0, span) {
                    Some(ComptimeValue::String(s)) => s,
                    Some(_) => "compile error (non-string message)".to_owned(),
                    None => {
                        return TirExpr {
                            ty: self.state.tys.never,
                            span,
                            kind: TirExprKind::Error,
                        };
                    }
                };
                self.state.diagnostics.push(
                    Diagnostic::error(ErrorCode::E0502, msg)
                        .with_primary_label(span, "`Compile::error` triggered here"),
                );
                TirExpr {
                    ty: self.state.tys.never,
                    span,
                    kind: TirExprKind::Error,
                }
            }
            StdBuiltinFn::TypeCallDecl => {
                if args.len() < 2 {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0301,
                            "`Type::callDecl` expects at least 2 arguments: (type, declName, ...args)",
                        )
                        .with_primary_label(span, "missing arguments"),
                    );
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                if !self.validate_comptime_type_arg(args[0], span) {
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                let Some(ComptimeValue::TypeVal(target_ty)) =
                    self.eval_comptime_expr(args[0], span)
                else {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0510,
                            "`Type::callDecl` first argument must be a compile-time `type`",
                        )
                        .with_primary_label(span, "expected compile-time type"),
                    );
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                };
                if self
                    .check_pure_comptime_expr(
                        args[1],
                        self.state.tys.string,
                        "`Type::callDecl` declaration name",
                    )
                    .is_none()
                {
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                let Some(ComptimeValue::String(decl_name)) = self.eval_comptime_expr(args[1], span)
                else {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0511,
                            "`Type::callDecl` second argument must be a compile-time `String`",
                        )
                        .with_primary_label(span, "expected compile-time declaration name"),
                    );
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                };
                let resolved_decl = {
                    let mut host = ComptimeHost {
                        hirs: self.hirs,
                        resolved: self.resolved,
                        tys: &mut self.state.tys,
                        interner: self.interner,
                        transparent_scopes: &self.transparent_scopes,
                        shorthand_record_exprs: &self.state.shorthand_record_exprs,
                        checking_defs: &self.checking_defs,
                        diagnostics: &mut self.state.diagnostics,
                    };
                    self.comptime
                        .resolve_type_decl(&mut host, target_ty, &decl_name, span, true)
                };
                let Some(decl_def_id) = resolved_decl else {
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                };
                let forwarded_args = &args[2..];
                if self.in_comptime_fn_def {
                    self.ensure_ctfe_deps_checked_for_def(decl_def_id);
                }
                if !self.in_comptime_fn_def && self.state.comptime_fns.contains(&decl_def_id) {
                    return self.eval_comptime_fn_call(
                        decl_def_id,
                        expr_id,
                        &[],
                        forwarded_args,
                        span,
                    );
                }
                if self.state.comptime_type_fns.contains_key(&decl_def_id) {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0511,
                            "`Type::callDecl` cannot invoke a `fn<comptime T: type>` template directly",
                        )
                        .with_primary_label(
                            span,
                            "comptime-type template not callable via `Type::callDecl`",
                        ),
                    );
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                let ty = self.instantiate_fn(decl_def_id, None, span);
                let callee_expr = TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::DefRef(decl_def_id),
                };
                self.finish_call_expr(callee_expr, forwarded_args, span)
            }
            b => {
                let expected_arity = match b {
                    StdBuiltinFn::TypeHasDecl => 2,
                    StdBuiltinFn::TypeIsRecord
                    | StdBuiltinFn::TypeFields
                    | StdBuiltinFn::TypeIsVariant
                    | StdBuiltinFn::TypeVariants
                    | StdBuiltinFn::TypeIsOpaque
                    | StdBuiltinFn::TypeIsOption
                    | StdBuiltinFn::TypeInner
                    | StdBuiltinFn::TypeIsArray
                    | StdBuiltinFn::TypeIsTuple
                    | StdBuiltinFn::TypeIsDict
                    | StdBuiltinFn::TypeIsPrimitive => 1,
                    _ => args.len(),
                };
                if args.len() != expected_arity {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0301,
                            format!(
                                "expected {expected_arity} argument(s), found {}",
                                args.len()
                            ),
                        )
                        .with_primary_label(span, "argument count mismatch"),
                    );
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                if matches!(
                    b,
                    StdBuiltinFn::TypeInner | StdBuiltinFn::TypeFields | StdBuiltinFn::TypeVariants
                ) {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0503,
                            "compile-time reflection metadata or `type` builtin cannot be used as a runtime value",
                        )
                        .with_primary_label(span, "comptime-only reflection builtin"),
                    );
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                if matches!(
                    b,
                    StdBuiltinFn::TypeIsRecord
                        | StdBuiltinFn::TypeIsVariant
                        | StdBuiltinFn::TypeIsOpaque
                        | StdBuiltinFn::TypeIsOption
                        | StdBuiltinFn::TypeIsArray
                        | StdBuiltinFn::TypeIsTuple
                        | StdBuiltinFn::TypeIsDict
                        | StdBuiltinFn::TypeIsPrimitive
                        | StdBuiltinFn::TypeHasDecl
                ) && !self.validate_comptime_type_arg(args[0], span)
                {
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                if b == StdBuiltinFn::TypeHasDecl
                    && self
                        .check_pure_comptime_expr(
                            args[1],
                            self.state.tys.string,
                            "`Type::hasDecl` declaration name",
                        )
                        .is_none()
                {
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                let Some(val) = self.eval_comptime_expr(expr_id, span) else {
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                };
                let ty = self.comptime_value_ty(&val);
                self.comptime_value_to_tir(val, ty, span)
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn emit_spec_e0503(
        &mut self,
        msg: String,
        label: &str,
        note: Option<&str>,
        span: Span,
    ) -> TirExpr {
        let mut diag = Diagnostic::error(ErrorCode::E0503, msg).with_primary_label(span, label);
        if let Some(note) = note {
            diag = diag.with_note(note);
        }
        self.state.diagnostics.push(diag);
        TirExpr {
            ty: self.state.tys.error,
            span,
            kind: TirExprKind::Error,
        }
    }

    pub(crate) fn sorted_transparent_scopes(&self) -> Vec<ScopeOwner> {
        let mut scopes: Vec<ScopeOwner> = self.transparent_scopes.iter().copied().collect();
        scopes.sort();
        scopes
    }

    pub(crate) fn push_scc_frame(&mut self) {
        self.spec_scc_stack
            .push((self.spec_depth, self.effect_barrier_depth, Vec::new()));
    }

    pub(crate) fn pop_and_finalize_scc_frame(&mut self, span: Span) {
        if let Some((_, _, group)) = self.spec_scc_stack.pop()
            && !group.is_empty()
        {
            self.finalize_scc_group(group, span);
        }
    }

    pub(crate) fn record_completed_in_scc(
        &mut self,
        key: SpecializeKey,
        def_id: DefId,
        fn_idx: usize,
    ) {
        if self.spec_scc_stack.is_empty() {
            self.spec_scc_stack
                .push((0, self.effect_barrier_depth, Vec::new()));
        }
        if let Some((_, _, list)) = self.spec_scc_stack.last_mut() {
            list.push((key, def_id, fn_idx));
        }
    }

    /// When a specialization finishes at the current SCC frame's base depth, run a monotone effect
    /// & ABI fixpoint across all functions produced in that group so recursive/mutually recursive
    /// specializations propagate `Ask` / `Throw` effects and `WithCtx` ABI consistently.
    pub(crate) fn finalize_scc_if_root(&mut self, span: Span) {
        let should_run = self
            .spec_scc_stack
            .last()
            .is_some_and(|(base_depth, _, list)| {
                *base_depth == self.spec_depth && !list.is_empty()
            });
        if !should_run {
            return;
        }
        if let Some((_, _, list)) = self.spec_scc_stack.last_mut() {
            let group = std::mem::take(list);
            self.finalize_scc_group(group, span);
        }
    }

    fn finalize_scc_group(&mut self, group: Vec<SpecSccEntry>, span: Span) {
        if group.is_empty() {
            return;
        }
        if group.len() <= 1 && self.specialized_fns.get(group[0].2).is_none() {
            return;
        }

        let mut def_to_idx: FxIndexMap<DefId, usize> = fx_index_map();
        let mut infos: Vec<(SpecializeKey, DefId, usize, SpecializedFnInfo)> = Vec::new();
        for (key, def_id, fn_idx) in group {
            if let Some(info) = self.comptime.get_specialization(&key) {
                def_to_idx.insert(def_id, infos.len());
                infos.push((key, def_id, fn_idx, info));
            }
        }

        // Collect direct specialized-fn call edges (separating Ask-visible vs uncaught-Throw edges)
        let mut edges: Vec<Vec<(usize, bool)>> = vec![Vec::new(); infos.len()];
        for (caller_pos, &(_, _, fn_idx, _)) in infos.iter().enumerate() {
            let mut callees = Vec::new();
            collect_spec_callees(&self.specialized_fns[fn_idx].body, false, &mut callees);
            for (callee_def, inside_catch_all) in callees {
                if let Some(&callee_pos) = def_to_idx.get(&callee_def) {
                    edges[caller_pos].push((callee_pos, inside_catch_all));
                }
            }
        }

        // Monotone fixpoint loop: propagate Ask (always) & Throw (unless inside catch-all try).
        // Specializations with explicit `! { ... }` annotations must NOT be silently widened;
        // any undeclared Ask/Throw propagated into them is a type error (`E0401`/`E0402`).
        let mut changed = true;
        let mut reported_mismatch: FxIndexSet<(usize, Symbol)> = fx_index_set();
        let mut reported_undeclared_ask: FxIndexSet<(usize, Symbol)> = fx_index_set();
        let mut reported_undeclared_throw: FxIndexSet<(usize, Symbol)> = fx_index_set();
        while changed {
            changed = false;
            for caller_pos in 0..infos.len() {
                let caller_explicit = infos[caller_pos].3.has_explicit_effects;
                let caller_name = self.interner.resolve(infos[caller_pos].3.name).to_owned();
                let mut caller_eff = infos[caller_pos].3.effects.clone();
                let mut grew = false;
                for &(callee_pos, inside_catch_all) in &edges[caller_pos] {
                    let callee_eff = infos[callee_pos].3.effects.clone();
                    if let Some(ar) = &callee_eff.ask {
                        let rec = self.unify.normalize_record_row(ar);
                        if caller_explicit {
                            let decl_ask = caller_eff
                                .ask
                                .as_ref()
                                .map(|r| self.unify.normalize_record_row(r));
                            for (k, v) in rec.fields {
                                if let Some(da) = &decl_ask
                                    && let Some(&prev) = da.fields.get(&k)
                                {
                                    self.unify(prev, v, span);
                                } else if reported_undeclared_ask.insert((caller_pos, k)) {
                                    let fname = self.interner.resolve(k).to_owned();
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0401,
                                            format!(
                                                "undeclared `Ask` context field `{fname}` propagated via recursive specialization in `{caller_name}`"
                                            ),
                                        )
                                        .with_primary_label(span, "undeclared `Ask` propagated"),
                                    );
                                }
                            }
                        } else {
                            match &mut caller_eff.ask {
                                Some(cur) => {
                                    for (k, v) in rec.fields {
                                        if let Some(&prev) = cur.fields.get(&k) {
                                            self.unify(prev, v, span);
                                        } else {
                                            cur.fields.insert(k, v);
                                            grew = true;
                                        }
                                    }
                                }
                                None if !rec.fields.is_empty() => {
                                    caller_eff.ask = Some(RecordRow::closed(rec.fields));
                                    grew = true;
                                }
                                None => {}
                            }
                        }
                    }
                    if !inside_catch_all && let Some(vr) = &callee_eff.throw {
                        let var = self.unify.normalize_variant_row(vr);
                        if caller_explicit {
                            let decl_throw = caller_eff
                                .throw
                                .as_ref()
                                .map(|v| self.unify.normalize_variant_row(v));
                            for (tag, p) in var.cases {
                                if let Some(dt) = &decl_throw
                                    && let Some(&prev) = dt.cases.get(&tag)
                                {
                                    match (prev, p) {
                                        (Some(t1), Some(t2)) => self.unify(t1, t2, span),
                                        (None, None) => {}
                                        _ => {
                                            if reported_mismatch.insert((caller_pos, tag)) {
                                                let tname = self.interner.resolve(tag).to_owned();
                                                self.state.diagnostics.push(
                                                    Diagnostic::error(
                                                        ErrorCode::E0312,
                                                        format!(
                                                            "variant tag `#{tname}` thrown with inconsistent payload across recursive specialization"
                                                        ),
                                                    )
                                                    .with_primary_label(span, "payload mismatch"),
                                                );
                                            }
                                        }
                                    }
                                } else if reported_undeclared_throw.insert((caller_pos, tag)) {
                                    let tname = self.interner.resolve(tag).to_owned();
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0402,
                                            format!(
                                                "undeclared `Throw` variant `#{tname}` propagated via recursive specialization in `{caller_name}`"
                                            ),
                                        )
                                        .with_primary_label(span, "undeclared `Throw` propagated"),
                                    );
                                }
                            }
                        } else {
                            match &mut caller_eff.throw {
                                Some(cur) => {
                                    for (tag, p) in var.cases {
                                        if let Some(&prev) = cur.cases.get(&tag) {
                                            match (prev, p) {
                                                (Some(t1), Some(t2)) => self.unify(t1, t2, span),
                                                (None, None) => {}
                                                _ => {
                                                    if reported_mismatch.insert((caller_pos, tag)) {
                                                        let tname =
                                                            self.interner.resolve(tag).to_owned();
                                                        self.state.diagnostics.push(
                                                            Diagnostic::error(
                                                                ErrorCode::E0312,
                                                                format!(
                                                                    "variant tag `#{tname}` thrown with inconsistent payload across recursive specialization"
                                                                ),
                                                            )
                                                            .with_primary_label(
                                                                span,
                                                                "payload mismatch",
                                                            ),
                                                        );
                                                    }
                                                }
                                            }
                                        } else {
                                            cur.cases.insert(tag, p);
                                            grew = true;
                                        }
                                    }
                                }
                                None if !var.cases.is_empty() => {
                                    caller_eff.throw = Some(VariantRow::closed(var.cases));
                                    grew = true;
                                }
                                None => {}
                            }
                        }
                    }
                }
                if grew {
                    infos[caller_pos].3.effects = caller_eff;
                    changed = true;
                }
            }
        }

        // Compute final ABIs, update cache, clear barrier entries, and patch every TirFn + Call + Provide
        let mut final_abis: FxIndexMap<DefId, EffectAbi> = fx_index_map();
        for (key, def_id, fn_idx, mut info) in infos {
            let new_abi = info.effects.abi();
            info.abi = new_abi;
            info.in_progress = false;
            self.spec_barrier_depth.shift_remove(&def_id);
            final_abis.insert(def_id, new_abi);
            self.specialized_fns[fn_idx].abi = new_abi;
            self.comptime.record_specialization(key, info);
        }
        for (&def_id, &pos) in &def_to_idx {
            let _ = pos;
            let fn_abi = final_abis[&def_id];
            for sf in &mut self.specialized_fns {
                if sf.def_id == def_id {
                    patch_scc_expr(&mut sf.body, &final_abis, fn_abi == EffectAbi::WithCtx);
                    break;
                }
            }
        }
    }

    fn effect_row_from_ambient(&mut self, ambient: &AmbientEffects) -> EffectRow {
        let mut ask_fields = fx_index_map();
        for (&k, &(v, _)) in &ambient.ask_fields {
            ask_fields.insert(k, v);
        }
        let mut ask_tail = RowTail::Closed;
        for &(t, tspan) in &ambient.ask_open_tails {
            if ask_tail == RowTail::Closed {
                ask_tail = t;
            } else if t != RowTail::Closed && t != ask_tail {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0503,
                        "specialized function cannot combine multiple distinct open `Ask` row tails",
                    )
                    .with_primary_label(tspan, "conflicting open `Ask` row tail"),
                );
            }
        }
        let mut throw_cases = fx_index_map();
        for (&tag, &(p, _)) in &ambient.throw_cases {
            throw_cases.insert(tag, p);
        }
        let mut throw_tail = RowTail::Closed;
        for &(t, tspan) in &ambient.throw_open_tails {
            if throw_tail == RowTail::Closed {
                throw_tail = t;
            } else if t != RowTail::Closed && t != throw_tail {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0503,
                        "specialized function cannot combine multiple distinct open `Throw` row tails",
                    )
                    .with_primary_label(tspan, "conflicting open `Throw` row tail"),
                );
            }
        }
        for &(_, tspan) in &ambient.throw_ty_params {
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0503,
                    "specialized function cannot infer an unconstrained `Task` error type parameter; declare explicit effects",
                )
                .with_primary_label(tspan, "unconstrained error type parameter"),
            );
        }
        let mut eff_tail = EffectTail::Closed;
        let mut performed_ask = ambient.performed_ask_span;
        for &(pt, pspan) in &ambient.poly_tails {
            let resolved = self
                .unify
                .normalize_effect_row(&EffectRow::new(None, None, pt));
            if let Some(ar) = resolved.ask {
                performed_ask.get_or_insert(pspan);
                let flat = self.unify.normalize_record_row(&ar);
                for (k, v) in flat.fields {
                    if let Some(&prev) = ask_fields.get(&k) {
                        self.unify_in_container(prev, v, pspan);
                    } else {
                        ask_fields.insert(k, v);
                    }
                }
                if flat.tail != RowTail::Closed {
                    if ask_tail == RowTail::Closed {
                        ask_tail = flat.tail;
                    } else if ask_tail != flat.tail {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0503,
                                "specialized function cannot combine multiple distinct open `Ask` row tails",
                            )
                            .with_primary_label(pspan, "conflicting open `Ask` row tail"),
                        );
                    }
                }
            }
            if let Some(vr) = resolved.throw {
                let flat = self.unify.normalize_variant_row(&vr);
                for (tag, p) in flat.cases {
                    if let Some(&prev) = throw_cases.get(&tag) {
                        match (prev, p) {
                            (Some(t1), Some(t2)) => self.unify_in_container(t1, t2, pspan),
                            (None, None) => {}
                            _ => {
                                let tname = self.interner.resolve(tag).to_owned();
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0312,
                                        format!(
                                            "variant tag `#{tname}` thrown with inconsistent payload"
                                        ),
                                    )
                                    .with_primary_label(pspan, "payload mismatch"),
                                );
                            }
                        }
                    } else {
                        throw_cases.insert(tag, p);
                    }
                }
                if flat.tail != RowTail::Closed {
                    if throw_tail == RowTail::Closed {
                        throw_tail = flat.tail;
                    } else if throw_tail != flat.tail {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0503,
                                "specialized function cannot combine multiple distinct open `Throw` row tails",
                            )
                            .with_primary_label(pspan, "conflicting open `Throw` row tail"),
                        );
                    }
                }
            }
            if resolved.tail != EffectTail::Closed {
                if eff_tail == EffectTail::Closed {
                    eff_tail = resolved.tail;
                } else if eff_tail != resolved.tail {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0503,
                            "specialized function cannot combine multiple distinct polymorphic effect tails",
                        )
                        .with_primary_label(pspan, "conflicting effect row tail"),
                    );
                }
            }
        }
        let ask =
            (!ask_fields.is_empty() || ask_tail != RowTail::Closed || performed_ask.is_some())
                .then(|| RecordRow::open(ask_fields, ask_tail));
        let throw = (!throw_cases.is_empty() || throw_tail != RowTail::Closed)
            .then(|| VariantRow::open(throw_cases, throw_tail));
        EffectRow::new(ask, throw, eff_tail)
    }

    /// Assign fresh disjoint `LocalId`s to all locals introduced within an unrolled `comptime for`
    /// iteration or specialized `fn<comptime T: type>` body so JS hygiene and `local_tys` never collide.
    fn remap_unrolled_tir_locals(
        &mut self,
        expr: &mut TirExpr,
        initial: Option<&FxIndexMap<LocalId, LocalId>>,
    ) {
        let mut map = initial.cloned().unwrap_or_else(fx_index_map);
        self.remap_expr_locals(expr, &mut map);
    }

    fn alloc_remapped_local(
        &mut self,
        orig: LocalId,
        map: &mut FxIndexMap<LocalId, LocalId>,
    ) -> LocalId {
        if let Some(&existing) = map.get(&orig) {
            return existing;
        }
        let fresh = LocalId(self.next_synth_local);
        self.next_synth_local += 1;
        if let Some(&ty) = self.local_tys.get(&orig) {
            self.local_tys.insert(fresh, ty);
        }
        map.insert(orig, fresh);
        fresh
    }

    fn remap_pat_locals(&mut self, pat: &mut TirPat, map: &mut FxIndexMap<LocalId, LocalId>) {
        match pat {
            TirPat::Ident(lid, _) => {
                *lid = self.alloc_remapped_local(*lid, map);
            }
            TirPat::Variant { payload, .. } => {
                if let Some(p) = payload {
                    self.remap_pat_locals(p, map);
                }
            }
            TirPat::Tuple(xs) | TirPat::Or(xs) => {
                for x in xs {
                    self.remap_pat_locals(x, map);
                }
            }
            TirPat::Record { fields, .. } => {
                for (_, p) in fields {
                    self.remap_pat_locals(p, map);
                }
            }
            TirPat::Wildcard | TirPat::Literal(_) => {}
        }
    }

    fn remap_expr_locals(&mut self, expr: &mut TirExpr, map: &mut FxIndexMap<LocalId, LocalId>) {
        match &mut expr.kind {
            TirExprKind::Local(lid) => {
                if let Some(&fresh) = map.get(lid) {
                    *lid = fresh;
                }
            }
            TirExprKind::Variant { payload, .. } => {
                if let Some(p) = payload {
                    self.remap_expr_locals(p, map);
                }
            }
            TirExprKind::Record { spread, fields } => {
                if let Some(s) = spread {
                    self.remap_expr_locals(s, map);
                }
                for (_, v) in fields {
                    self.remap_expr_locals(v, map);
                }
            }
            TirExprKind::Array(xs) | TirExprKind::Tuple(xs) => {
                for x in xs {
                    self.remap_expr_locals(x, map);
                }
            }
            TirExprKind::Unary { expr: inner, .. }
            | TirExprKind::Throw(inner)
            | TirExprKind::Await(inner)
            | TirExprKind::Field { base: inner, .. }
            | TirExprKind::EffectAdapt { inner, .. } => {
                self.remap_expr_locals(inner, map);
            }
            TirExprKind::Binary { lhs, rhs, .. } => {
                self.remap_expr_locals(lhs, map);
                self.remap_expr_locals(rhs, map);
            }
            TirExprKind::Call { callee, args, .. } => {
                self.remap_expr_locals(callee, map);
                for a in args {
                    self.remap_expr_locals(a, map);
                }
            }
            TirExprKind::Block { stmts, tail } => {
                for s in stmts {
                    self.remap_stmt_locals(s, map);
                }
                if let Some(t) = tail {
                    self.remap_expr_locals(t, map);
                }
            }
            TirExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.remap_expr_locals(cond, map);
                self.remap_expr_locals(then_branch, map);
                if let Some(eb) = else_branch {
                    self.remap_expr_locals(eb, map);
                }
            }
            TirExprKind::Match {
                scrutinee, arms, ..
            } => {
                self.remap_expr_locals(scrutinee, map);
                for arm in arms {
                    let mut arm_map = map.clone();
                    self.remap_pat_locals(&mut arm.pat, &mut arm_map);
                    if let Some(g) = &mut arm.guard {
                        self.remap_expr_locals(g, &mut arm_map);
                    }
                    self.remap_expr_locals(&mut arm.body, &mut arm_map);
                }
            }
            TirExprKind::Try {
                body,
                catch_binder,
                arms,
                ..
            } => {
                self.remap_expr_locals(body, map);
                let mut catch_map = map.clone();
                if let Some((lid, _)) = catch_binder {
                    *lid = self.alloc_remapped_local(*lid, &mut catch_map);
                }
                for arm in arms {
                    let mut arm_map = catch_map.clone();
                    self.remap_pat_locals(&mut arm.pat, &mut arm_map);
                    if let Some(g) = &mut arm.guard {
                        self.remap_expr_locals(g, &mut arm_map);
                    }
                    self.remap_expr_locals(&mut arm.body, &mut arm_map);
                }
            }
            TirExprKind::Provide { env, body, .. } => {
                self.remap_expr_locals(env, map);
                self.remap_expr_locals(body, map);
            }
            TirExprKind::Closure { params, body, .. } => {
                let mut closure_map = map.clone();
                for (lid, _, _) in params {
                    *lid = self.alloc_remapped_local(*lid, &mut closure_map);
                }
                self.remap_expr_locals(body, &mut closure_map);
            }
            TirExprKind::Literal(_)
            | TirExprKind::DefRef(_)
            | TirExprKind::StdBuiltin(_)
            | TirExprKind::PerformAsk
            | TirExprKind::Error => {}
        }
    }

    fn remap_stmt_locals(&mut self, stmt: &mut TirStmt, map: &mut FxIndexMap<LocalId, LocalId>) {
        match stmt {
            TirStmt::Let { pat, value, .. } => {
                self.remap_expr_locals(value, map);
                self.remap_pat_locals(pat, map);
            }
            TirStmt::Assign { target, value } => {
                self.remap_expr_locals(value, map);
                if let Some(&fresh) = map.get(target) {
                    *target = fresh;
                }
            }
            TirStmt::For { pat, iter, body } => {
                self.remap_expr_locals(iter, map);
                let mut body_map = map.clone();
                self.remap_pat_locals(pat, &mut body_map);
                self.remap_expr_locals(body, &mut body_map);
            }
            TirStmt::While { cond, body } => {
                self.remap_expr_locals(cond, map);
                self.remap_expr_locals(body, map);
            }
            TirStmt::Return(e) => {
                if let Some(expr) = e {
                    self.remap_expr_locals(expr, map);
                }
            }
            TirStmt::Expr(e) | TirStmt::Throw(e) => {
                self.remap_expr_locals(e, map);
            }
            TirStmt::Break | TirStmt::Continue => {}
        }
    }
}

fn collect_spec_callees(expr: &TirExpr, inside_catch_all: bool, out: &mut Vec<(DefId, bool)>) {
    match &expr.kind {
        TirExprKind::Call { callee, args, .. } => {
            if let TirExprKind::DefRef(d) = callee.kind {
                out.push((d, inside_catch_all));
            }
            collect_spec_callees(callee, inside_catch_all, out);
            for a in args {
                collect_spec_callees(a, inside_catch_all, out);
            }
        }
        TirExprKind::Variant { payload, .. } => {
            if let Some(p) = payload {
                collect_spec_callees(p, inside_catch_all, out);
            }
        }
        TirExprKind::Record { spread, fields } => {
            if let Some(s) = spread {
                collect_spec_callees(s, inside_catch_all, out);
            }
            for (_, v) in fields {
                collect_spec_callees(v, inside_catch_all, out);
            }
        }
        TirExprKind::Array(xs) | TirExprKind::Tuple(xs) => {
            for x in xs {
                collect_spec_callees(x, inside_catch_all, out);
            }
        }
        TirExprKind::Unary { expr: inner, .. }
        | TirExprKind::Throw(inner)
        | TirExprKind::Await(inner)
        | TirExprKind::Field { base: inner, .. }
        | TirExprKind::EffectAdapt { inner, .. } => {
            collect_spec_callees(inner, inside_catch_all, out);
        }
        TirExprKind::Binary { lhs, rhs, .. } => {
            collect_spec_callees(lhs, inside_catch_all, out);
            collect_spec_callees(rhs, inside_catch_all, out);
        }
        TirExprKind::Block { stmts, tail } => {
            for s in stmts {
                collect_spec_stmt_callees(s, inside_catch_all, out);
            }
            if let Some(t) = tail {
                collect_spec_callees(t, inside_catch_all, out);
            }
        }
        TirExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_spec_callees(cond, inside_catch_all, out);
            collect_spec_callees(then_branch, inside_catch_all, out);
            if let Some(eb) = else_branch {
                collect_spec_callees(eb, inside_catch_all, out);
            }
        }
        TirExprKind::Match {
            scrutinee, arms, ..
        } => {
            collect_spec_callees(scrutinee, inside_catch_all, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_spec_callees(g, inside_catch_all, out);
                }
                collect_spec_callees(&arm.body, inside_catch_all, out);
            }
        }
        TirExprKind::Try {
            body,
            arms,
            caught_all,
            ..
        } => {
            collect_spec_callees(body, inside_catch_all || *caught_all, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_spec_callees(g, inside_catch_all, out);
                }
                collect_spec_callees(&arm.body, inside_catch_all, out);
            }
        }
        TirExprKind::Provide { env, body, .. } => {
            collect_spec_callees(env, inside_catch_all, out);
            collect_spec_callees(body, inside_catch_all, out);
        }
        TirExprKind::Closure { .. }
        | TirExprKind::Literal(_)
        | TirExprKind::Local(_)
        | TirExprKind::DefRef(_)
        | TirExprKind::StdBuiltin(_)
        | TirExprKind::PerformAsk
        | TirExprKind::Error => {}
    }
}

fn collect_spec_stmt_callees(stmt: &TirStmt, inside_catch_all: bool, out: &mut Vec<(DefId, bool)>) {
    match stmt {
        TirStmt::Let { value, .. }
        | TirStmt::Assign { value, .. }
        | TirStmt::Expr(value)
        | TirStmt::Throw(value) => collect_spec_callees(value, inside_catch_all, out),
        TirStmt::For { iter, body, .. } => {
            collect_spec_callees(iter, inside_catch_all, out);
            collect_spec_callees(body, inside_catch_all, out);
        }
        TirStmt::While { cond, body } => {
            collect_spec_callees(cond, inside_catch_all, out);
            collect_spec_callees(body, inside_catch_all, out);
        }
        TirStmt::Return(e) => {
            if let Some(expr) = e {
                collect_spec_callees(expr, inside_catch_all, out);
            }
        }
        TirStmt::Break | TirStmt::Continue => {}
    }
}

fn patch_scc_expr(
    expr: &mut TirExpr,
    final_abis: &FxIndexMap<DefId, EffectAbi>,
    enclosing_has_ctx: bool,
) {
    match &mut expr.kind {
        TirExprKind::Call {
            callee,
            callee_abi,
            args,
            ..
        } => {
            if let TirExprKind::DefRef(d) = callee.kind
                && let Some(&abi) = final_abis.get(&d)
            {
                *callee_abi = abi;
            }
            patch_scc_expr(callee, final_abis, enclosing_has_ctx);
            for a in args {
                patch_scc_expr(a, final_abis, enclosing_has_ctx);
            }
        }
        TirExprKind::Provide {
            env,
            body,
            has_outer_ctx,
        } => {
            if enclosing_has_ctx {
                *has_outer_ctx = true;
            }
            patch_scc_expr(env, final_abis, enclosing_has_ctx);
            patch_scc_expr(body, final_abis, true);
        }
        TirExprKind::Variant { payload, .. } => {
            if let Some(p) = payload {
                patch_scc_expr(p, final_abis, enclosing_has_ctx);
            }
        }
        TirExprKind::Record { spread, fields } => {
            if let Some(s) = spread {
                patch_scc_expr(s, final_abis, enclosing_has_ctx);
            }
            for (_, v) in fields {
                patch_scc_expr(v, final_abis, enclosing_has_ctx);
            }
        }
        TirExprKind::Array(xs) | TirExprKind::Tuple(xs) => {
            for x in xs {
                patch_scc_expr(x, final_abis, enclosing_has_ctx);
            }
        }
        TirExprKind::Unary { expr: inner, .. }
        | TirExprKind::Throw(inner)
        | TirExprKind::Await(inner)
        | TirExprKind::Field { base: inner, .. }
        | TirExprKind::EffectAdapt { inner, .. } => {
            patch_scc_expr(inner, final_abis, enclosing_has_ctx);
        }
        TirExprKind::Binary { lhs, rhs, .. } => {
            patch_scc_expr(lhs, final_abis, enclosing_has_ctx);
            patch_scc_expr(rhs, final_abis, enclosing_has_ctx);
        }
        TirExprKind::Block { stmts, tail } => {
            for s in stmts {
                patch_scc_stmt(s, final_abis, enclosing_has_ctx);
            }
            if let Some(t) = tail {
                patch_scc_expr(t, final_abis, enclosing_has_ctx);
            }
        }
        TirExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            patch_scc_expr(cond, final_abis, enclosing_has_ctx);
            patch_scc_expr(then_branch, final_abis, enclosing_has_ctx);
            if let Some(eb) = else_branch {
                patch_scc_expr(eb, final_abis, enclosing_has_ctx);
            }
        }
        TirExprKind::Match {
            scrutinee, arms, ..
        } => {
            patch_scc_expr(scrutinee, final_abis, enclosing_has_ctx);
            for arm in arms {
                if let Some(g) = &mut arm.guard {
                    patch_scc_expr(g, final_abis, enclosing_has_ctx);
                }
                patch_scc_expr(&mut arm.body, final_abis, enclosing_has_ctx);
            }
        }
        TirExprKind::Try { body, arms, .. } => {
            patch_scc_expr(body, final_abis, enclosing_has_ctx);
            for arm in arms {
                if let Some(g) = &mut arm.guard {
                    patch_scc_expr(g, final_abis, enclosing_has_ctx);
                }
                patch_scc_expr(&mut arm.body, final_abis, enclosing_has_ctx);
            }
        }
        TirExprKind::Closure { abi, body, .. } => {
            patch_scc_expr(body, final_abis, *abi == EffectAbi::WithCtx);
        }
        TirExprKind::Literal(_)
        | TirExprKind::Local(_)
        | TirExprKind::DefRef(_)
        | TirExprKind::StdBuiltin(_)
        | TirExprKind::PerformAsk
        | TirExprKind::Error => {}
    }
}

fn patch_scc_stmt(
    stmt: &mut TirStmt,
    final_abis: &FxIndexMap<DefId, EffectAbi>,
    enclosing_has_ctx: bool,
) {
    match stmt {
        TirStmt::Let { value, .. }
        | TirStmt::Assign { value, .. }
        | TirStmt::Expr(value)
        | TirStmt::Throw(value) => {
            patch_scc_expr(value, final_abis, enclosing_has_ctx);
        }
        TirStmt::For { iter, body, .. } => {
            patch_scc_expr(iter, final_abis, enclosing_has_ctx);
            patch_scc_expr(body, final_abis, enclosing_has_ctx);
        }
        TirStmt::While { cond, body } => {
            patch_scc_expr(cond, final_abis, enclosing_has_ctx);
            patch_scc_expr(body, final_abis, enclosing_has_ctx);
        }
        TirStmt::Return(e) => {
            if let Some(expr) = e {
                patch_scc_expr(expr, final_abis, enclosing_has_ctx);
            }
        }
        TirStmt::Break | TirStmt::Continue => {}
    }
}

#[cfg(test)]
mod tests {
    use yuzu_base::FileId;
    use yuzu_resolve::resolve_module;
    use yuzu_syntax::parse;

    use super::*;

    #[test]
    fn type_checks_closures_records_pipe_and_rejects_mismatch() {
        let mut interner = Interner::new();
        let src = r#"
fn apply(x: Int, f: (Int) -> Int) -> Int {
  f(x)
}

pub fn ok() -> Bool {
  let rec = { a: 1, b: "hi" };
  let updated = { ...rec, a: 2 };
  let n = updated.a |> apply((v) => v * 3);
  n == 6 && ({ a: 2, b: "hi" } == updated)
}

pub fn bad() -> Int {
  "oops" + 1
}
"#;
        let parsed = parse(FileId::new(0), src);
        let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
        let resolved = resolve_module(&lowered.hir, &interner);
        let checked = check_module(&lowered.hir, &resolved, &mut interner);

        assert!(resolved.diagnostics.is_empty());
        assert!(
            checked
                .diagnostics
                .iter()
                .any(|d| d.code == ErrorCode::E0300)
        );
    }

    #[test]
    fn row_polymorphism_lacks_and_row_narrowing() {
        let mut interner = Interner::new();
        let src = r#"
fn attachAudit<..R>(rec: { ..R }, now: Int) -> { updatedAt: Int, ..R } {
  { ...rec, updatedAt: now }
}

fn unwrapOrSkip<T, ..Rest>(state: [#Idle | #Ready(T) | ..Rest]) -> Option<[..Rest]> {
  match state {
    #Idle     => #None,
    #Ready(_) => #None,
    other     => #Some(other),
  }
}

pub fn good() -> Int {
  let r = attachAudit({ id: 1 }, 42);
  let _rem: Option<[#Failed(String)]> = unwrapOrSkip(#Failed("boom"));
  r.id + r.updatedAt
}

pub fn badDuplicate() -> Int {
  let r = attachAudit({ updatedAt: 1, id: 2 }, 42);
  r.id
}
"#;
        let parsed = parse(FileId::new(0), src);
        let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
        let resolved = resolve_module(&lowered.hir, &interner);
        let checked = check_module(&lowered.hir, &resolved, &mut interner);

        assert!(
            resolved.diagnostics.is_empty(),
            "{:?}",
            resolved.diagnostics
        );
        assert_eq!(checked.diagnostics.len(), 1, "{:?}", checked.diagnostics);
        assert_eq!(checked.diagnostics[0].code, ErrorCode::E0311);
    }

    #[test]
    fn opaque_boundary_and_recursive_json_value_alias() {
        let mut interner = Interner::new();
        let src = r#"
pub type JsonValue = [
  | #Null
  | #Bool(Bool)
  | #Num(Float)
  | #Str(String)
  | #Arr(Array<JsonValue>)
  | #Obj(Dict<String, JsonValue>)
];

pub mod Email {
  pub opaque type T = String;

  pub fn make(raw: String) -> T {
    raw
  }

  pub fn toStr(e: T) -> String {
    e
  }

  pub fn same(a: T, b: T) -> Bool {
    a == b
  }
}

pub fn okJson(v: JsonValue) -> Bool {
  v == #Arr([#Null, #Str("hi")])
}

pub fn badOpaqueAssign() -> Email::T {
  "raw@example.com"
}

pub fn badOpaqueEq(a: Email::T, b: Email::T) -> Bool {
  a == b
}
"#;
        let parsed = parse(FileId::new(0), src);
        let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
        let resolved = resolve_module(&lowered.hir, &interner);
        let checked = check_module(&lowered.hir, &resolved, &mut interner);

        assert!(
            resolved.diagnostics.is_empty(),
            "{:?}",
            resolved.diagnostics
        );
        assert!(
            checked
                .diagnostics
                .iter()
                .any(|d| d.code == ErrorCode::E0320),
            "{:?}",
            checked.diagnostics
        );
        assert!(
            checked
                .diagnostics
                .iter()
                .any(|d| d.code == ErrorCode::E0341),
            "{:?}",
            checked.diagnostics
        );
    }

    #[test]
    fn reviewer_soundness_regressions_are_rejected_and_generic_recursive_terminates() {
        let mut interner = Interner::new();
        // 1. Symmetric Never coercion must be rejected (E0300)
        let s1 = "pub fn coerce<A, B>(x: A) -> B { let n: Never = x; n }";
        let p1 = parse(FileId::new(0), s1);
        let l1 = lower_file(FileId::new(0), &p1.syntax(), &mut interner);
        let r1 = resolve_module(&l1.hir, &interner);
        let c1 = check_module(&l1.hir, &r1, &mut interner);
        assert!(
            c1.diagnostics.iter().any(|d| d.code == ErrorCode::E0300),
            "coerce via Never must fail: {:?}",
            c1.diagnostics
        );

        // 2. Stale RowTail clobbering must be rejected (E0310)
        let s2 = r#"
fn pair<..R>(x: { f: { ..R }, ..R }) -> ({ ..R }, { f: { ..R }, ..R }) { (x.f, x) }
pub fn boom() -> Int {
  let (fake, _) = pair({ f: { a: 1 }, b: "hello" });
  String::len(fake.b)
}
"#;
        let p2 = parse(FileId::new(0), s2);
        let l2 = lower_file(FileId::new(0), &p2.syntax(), &mut interner);
        let r2 = resolve_module(&l2.hir, &interner);
        let c2 = check_module(&l2.hir, &r2, &mut interner);
        assert!(
            c2.diagnostics.iter().any(|d| d.code == ErrorCode::E0310),
            "stale tail clobbering must fail: {:?}",
            c2.diagnostics
        );

        // 3. Lacks drop when linking Infer row var to rigid Param must fail (E0311)
        let s3 = r#"
fn attachAudit<..R>(rec: { ..R }, now: Int) -> { updatedAt: Int, ..R } { { ...rec, updatedAt: now } }
fn bypass<..S>(rec: { ..S }) -> Int {
  let r = attachAudit(rec, 42);
  r.updatedAt
}
"#;
        let p3 = parse(FileId::new(0), s3);
        let l3 = lower_file(FileId::new(0), &p3.syntax(), &mut interner);
        let r3 = resolve_module(&l3.hir, &interner);
        let c3 = check_module(&l3.hir, &r3, &mut interner);
        assert!(
            c3.diagnostics.iter().any(|d| d.code == ErrorCode::E0311),
            "lacks drop on rigid param must fail: {:?}",
            c3.diagnostics
        );

        // 4. Generic variant alias must substitute row tail properly (E0300 on mismatch)
        let s4 = r#"
pub type OpenVar<..V> = [#A | ..V];
pub fn badCast<..R1, ..R2>(x: OpenVar<..R1>) -> OpenVar<..R2> { x }
"#;
        let p4 = parse(FileId::new(0), s4);
        let l4 = lower_file(FileId::new(0), &p4.syntax(), &mut interner);
        let r4 = resolve_module(&l4.hir, &interner);
        let c4 = check_module(&l4.hir, &r4, &mut interner);
        assert!(
            c4.diagnostics.iter().any(|d| d.code == ErrorCode::E0300),
            "generic variant alias row cast must fail: {:?}",
            c4.diagnostics
        );

        // 5. Generic recursive alias & transparent recursive opaque terminate without stack overflow
        let s5 = r#"
pub type List<T> = [#Nil | #Cons((T, List<T>))];

pub mod OpaqueList {
  pub opaque type T<X> = [#Nil | #Cons((X, T<X>))];
  pub fn single(v: Int) -> T<Int> { #Cons((v, #Nil)) }
  pub fn same(a: T<Int>, b: T<Int>) -> Bool { a == b }
}

pub fn checkList(xs: List<Int>, ys: List<Int>) -> Bool {
  let z: List<Int> = #Cons((1, xs));
  z == ys
}
"#;
        let p5 = parse(FileId::new(0), s5);
        let l5 = lower_file(FileId::new(0), &p5.syntax(), &mut interner);
        let r5 = resolve_module(&l5.hir, &interner);
        let c5 = check_module(&l5.hir, &r5, &mut interner);
        assert!(c5.diagnostics.is_empty(), "{:?}", c5.diagnostics);

        // 6. Opaque type is not a constructor guard for unguarded cycles (E0330)
        let s6 = r#"
opaque type O<T> = T;
type Bad<X> = O<Bad<X>>;
"#;
        let p6 = parse(FileId::new(0), s6);
        let l6 = lower_file(FileId::new(0), &p6.syntax(), &mut interner);
        let r6 = resolve_module(&l6.hir, &interner);
        let c6 = check_module(&l6.hir, &r6, &mut interner);
        assert!(
            c6.diagnostics.iter().any(|d| d.code == ErrorCode::E0330),
            "opaque-wrapped cycle must fail with E0330: {:?}",
            c6.diagnostics
        );
    }

    #[test]
    fn comptime_value_to_tir_defense_in_depth_rejects_mismatched_values() {
        struct AdversarialEngine(ComptimeValue);
        impl ComptimeEngine for AdversarialEngine {
            fn eval_comptime_fn(
                &mut self,
                _host: &mut ComptimeHost<'_>,
                _def_id: DefId,
                _args: &[ComptimeValue],
                _call_span: Span,
            ) -> Option<ComptimeValue> {
                Some(self.0.clone())
            }
            fn eval_expr(
                &mut self,
                _host: &mut ComptimeHost<'_>,
                _file: FileId,
                _expr_id: ExprId,
                _env: &ComptimeEnv,
                _call_span: Span,
            ) -> Option<ComptimeValue> {
                Some(ComptimeValue::Int(1))
            }
            fn reserve_specialization(
                &mut self,
                _host: &mut ComptimeHost<'_>,
                _key: SpecializeKey,
                _span: Span,
            ) -> SpecializeReserve {
                SpecializeReserve::Reserved
            }
            fn record_specialization(&mut self, _key: SpecializeKey, _info: SpecializedFnInfo) {}
            fn remove_specialization(&mut self, _key: &SpecializeKey) {}
            fn get_specialization(&self, _key: &SpecializeKey) -> Option<SpecializedFnInfo> {
                None
            }
            fn consume_fuel_step(&mut self, _host: &mut ComptimeHost<'_>, _span: Span) -> bool {
                true
            }
            fn resolve_type_decl(
                &mut self,
                _host: &mut ComptimeHost<'_>,
                _target_ty: TyId,
                _decl_name: &str,
                _span: Span,
                _emit_error: bool,
            ) -> Option<DefId> {
                None
            }
        }

        let cases = [
            // Int returned where `{ x: Int }` is expected
            (
                "comptime fn f() -> { x: Int } { { x: 1 } } pub const C: { x: Int } = f();",
                ComptimeValue::Int(42),
            ),
            // Out-of-safe-range Int returned where `Int` is expected
            (
                "comptime fn f() -> Int { 1 } pub const C: Int = f();",
                ComptimeValue::Int(i64::MAX),
            ),
            // Wrong variant tag returned where `[#A | #B(Int)]` is expected
            (
                "comptime fn f() -> [#A | #B(Int)] { #A } pub const C: [#A | #B(Int)] = f();",
                ComptimeValue::String("A".to_owned()),
            ),
            // Wrong tuple arity
            (
                "comptime fn f() -> (Int, String) { (1, \"a\") } pub const C: (Int, String) = f();",
                ComptimeValue::Tuple(vec![ComptimeValue::Int(1)]),
            ),
            // Malformed BigInt raw strings must be rejected (prevents JS injection in printer)
            (
                "comptime fn f() -> BigInt { 1n } pub const C: BigInt = f();",
                ComptimeValue::BigInt(String::new()),
            ),
            (
                "comptime fn f() -> BigInt { 1n } pub const C: BigInt = f();",
                ComptimeValue::BigInt("1; evil()".to_owned()),
            ),
        ];

        for (src, bad_val) in cases {
            let mut interner = Interner::new();
            let parsed = parse(FileId::new(0), src);
            let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
            let resolved = resolve_module(&lowered.hir, &interner);
            let mut engine = AdversarialEngine(bad_val);
            let checked =
                check_module_with_comptime(&lowered.hir, &resolved, &mut interner, &mut engine);
            assert!(
                checked
                    .diagnostics
                    .iter()
                    .any(|d| d.code == ErrorCode::E0503),
                "expected E0503 defense-in-depth rejection for `{src}`, got: {:?}",
                checked.diagnostics
            );
        }

        // Nested Opaque validation: valid `Outer(Inner(1))` succeeds; bogus `Outer(Outer(1))` fails
        let opaque_src = r#"
pub opaque type Inner = Int;
pub opaque type Outer = Inner;
comptime fn f() -> Outer { 1 }
pub const C: Outer = f();
"#;
        {
            let mut interner = Interner::new();
            let parsed = parse(FileId::new(0), opaque_src);
            let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
            let resolved = resolve_module(&lowered.hir, &interner);
            let inner_id = resolved
                .defs
                .iter()
                .find(|d| d.name.display(&interner) == "Inner")
                .map(|d| d.id)
                .expect("Inner def");
            let outer_id = resolved
                .defs
                .iter()
                .find(|d| d.name.display(&interner) == "Outer")
                .map(|d| d.id)
                .expect("Outer def");

            // Valid nested opaque
            let valid_val = ComptimeValue::Opaque {
                def_id: outer_id,
                inner: Box::new(ComptimeValue::Opaque {
                    def_id: inner_id,
                    inner: Box::new(ComptimeValue::Int(1)),
                }),
            };
            let mut ok_engine = AdversarialEngine(valid_val);
            let ok_checked =
                check_module_with_comptime(&lowered.hir, &resolved, &mut interner, &mut ok_engine);
            assert!(
                ok_checked.diagnostics.is_empty(),
                "valid nested Opaque(Outer, Opaque(Inner, 1)) must succeed, got: {:?}",
                ok_checked.diagnostics
            );

            // Bogus double-wrapped opaque
            let bad_val = ComptimeValue::Opaque {
                def_id: outer_id,
                inner: Box::new(ComptimeValue::Opaque {
                    def_id: outer_id,
                    inner: Box::new(ComptimeValue::Int(1)),
                }),
            };
            let mut bad_engine = AdversarialEngine(bad_val);
            let bad_checked =
                check_module_with_comptime(&lowered.hir, &resolved, &mut interner, &mut bad_engine);
            assert!(
                bad_checked
                    .diagnostics
                    .iter()
                    .any(|d| d.code == ErrorCode::E0503),
                "double-wrapped Opaque(Outer, Opaque(Outer, 1)) must be rejected with E0503, got: {:?}",
                bad_checked.diagnostics
            );
        }
    }

    #[test]
    fn comptime_if_cond_enforces_static_types_opaque_boundaries_and_purity() {
        let check_src = |src: &str| {
            let mut interner = Interner::new();
            let parsed = parse(FileId::new(0), src);
            let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
            let resolved = resolve_module(&lowered.hir, &interner);
            assert!(
                resolved.diagnostics.is_empty(),
                "unexpected resolve diagnostics for `{src}`: {:?}",
                resolved.diagnostics
            );
            check_module(&lowered.hir, &resolved, &mut interner)
        };

        // 1. Opaque boundary violation in `comptime if` condition (`Secret::VAL == 42`) -> E0320
        let c1 = check_src(
            r#"
mod Secret {
  pub opaque type T = Int;
  pub const VAL: T = 42;
}
pub const X: Int = comptime if Secret::VAL == 42 { 1 } else { 2 };
"#,
        );
        assert!(
            c1.diagnostics.iter().any(|d| d.code == ErrorCode::E0320),
            "expected E0320 for opaque == underlying in comptime if, got: {:?}",
            c1.diagnostics
        );

        // 2. Opaque equality outside defining module (`Secret::VAL == Secret::VAL`) -> E0341
        let c2 = check_src(
            r#"
mod Secret {
  pub opaque type T = Int;
  pub const VAL: T = 42;
}
pub const X: Int = comptime if Secret::VAL == Secret::VAL { 1 } else { 2 };
"#,
        );
        assert!(
            c2.diagnostics.iter().any(|d| d.code == ErrorCode::E0341),
            "expected E0341 for opaque == opaque outside defining mod, got: {:?}",
            c2.diagnostics
        );

        // 3. Opaque String passed as `Type::hasDecl` name argument outside defining mod -> E0320
        let c3 = check_src(
            r#"
from "std:type" use Type;
mod Secret {
  pub opaque type Name = String;
  pub const N: Name = "parseJson";
}
fn f<comptime T: type>() -> Int {
  comptime if Type::hasDecl(T, Secret::N) { 1 } else { 2 }
}
pub const X: Int = f<Int>();
"#,
        );
        assert!(
            c3.diagnostics.iter().any(|d| d.code == ErrorCode::E0320),
            "expected E0320 for opaque String in Type::hasDecl, got: {:?}",
            c3.diagnostics
        );

        // 4. Non-Bool condition (`comptime if 123`) -> E0300
        let c4 = check_src("pub const X: Int = comptime if 123 { 1 } else { 2 };");
        assert!(
            c4.diagnostics.iter().any(|d| d.code == ErrorCode::E0300),
            "expected E0300 for non-Bool comptime if condition, got: {:?}",
            c4.diagnostics
        );

        // 5. Type mismatch in condition (`comptime if 1 == "a"`) -> E0300
        let c5 = check_src(r#"pub const X: Int = comptime if 1 == "a" { 1 } else { 2 };"#);
        assert!(
            c5.diagnostics.iter().any(|d| d.code == ErrorCode::E0300),
            "expected E0300 for mismatched equality in comptime if, got: {:?}",
            c5.diagnostics
        );

        // 6. Impure `Ask` effect inside `comptime if` condition -> E0401 (does not pollute outer fn)
        let c6 = check_src(
            r#"
pub fn bad() -> Int ! { Ask<{ flag: Bool }> } {
  let _ = perform Ask().flag;
  comptime if (perform Ask()).flag { 1 } else { 2 }
}
"#,
        );
        assert!(
            c6.diagnostics.iter().any(|d| d.code == ErrorCode::E0401),
            "expected E0401 for Ask effect in comptime if condition, got: {:?}",
            c6.diagnostics
        );

        // 7. Extra-arity `Type::hasDecl(T, Secret::N, 0)` must be rejected with E0301
        let c7 = check_src(
            r#"
from "std:type" use Type;
mod Secret {
  pub opaque type Name = String;
  pub const N: Name = "parseJson";
}
fn f<comptime T: type>() -> Int {
  comptime if Type::hasDecl(T, Secret::N, 0) { 1 } else { 2 }
}
pub const X: Int = f<Int>();
"#,
        );
        assert!(
            c7.diagnostics.iter().any(|d| d.code == ErrorCode::E0301),
            "expected E0301 for extra-arity Type::hasDecl bypass, got: {:?}",
            c7.diagnostics
        );

        // 8. Arbitrary runtime `if Secret::VAL == 42` inside `Type::isOpaque(...)` must be rejected with E0510
        let c8 = check_src(
            r#"
from "std:type" use Type;
mod Secret {
  pub opaque type T = Int;
  pub const VAL: T = 42;
}
fn leak<comptime A: type, comptime B: type>() -> Int {
  comptime if Type::isOpaque(if Secret::VAL == 42 { A } else { B }) { 1 } else { 2 }
}
pub const EXFIL: Int = leak<Secret::T, Int>();
"#,
        );
        assert!(
            c8.diagnostics.iter().any(|d| d.code == ErrorCode::E0510),
            "expected E0510 for runtime conditional in Type::isOpaque arg, got: {:?}",
            c8.diagnostics
        );

        // 9. `comptime if Secret::VAL == 42` inside `Type::isOpaque(...)` must be rejected with E0320
        let c9 = check_src(
            r#"
from "std:type" use Type;
mod Secret {
  pub opaque type T = Int;
  pub const VAL: T = 42;
}
fn leak<comptime A: type, comptime B: type>() -> Int {
  comptime if Type::isOpaque(comptime if Secret::VAL == 42 { A } else { B }) { 1 } else { 2 }
}
pub const EXFIL: Int = leak<Secret::T, Int>();
"#,
        );
        assert!(
            c9.diagnostics.iter().any(|d| d.code == ErrorCode::E0320),
            "expected E0320 for opaque violation in comptime if inside Type::isOpaque arg, got: {:?}",
            c9.diagnostics
        );

        // 10. Opaque leak via `Compile::error(if Secret::VAL == 42 { ... })` outside `comptime fn` -> E0320
        let c10 = check_src(
            r#"
mod Secret {
  pub opaque type T = Int;
  pub const VAL: T = 42;
}
pub fn bad() -> Int {
  Compile::error(if Secret::VAL == 42 { "yes" } else { "no" })
}
"#,
        );
        assert!(
            c10.diagnostics.iter().any(|d| d.code == ErrorCode::E0320),
            "expected E0320 for opaque violation in Compile::error message, got: {:?}",
            c10.diagnostics
        );

        // 11. `let inner = Type::inner(if Secret::VAL == 42 { A } else { B });` inside `comptime if` -> E0510
        let c11 = check_src(
            r#"
from "std:type" use Type;
mod Secret {
  pub opaque type T = Int;
  pub const VAL: T = 42;
}
fn leak<comptime A: type, comptime B: type>() -> Int {
  comptime if {
    let inner = Type::inner(if Secret::VAL == 42 { A } else { B });
    Type::isOpaque(inner)
  } { 1 } else { 2 }
}
pub const EXFIL: Int = leak<Array<Secret::T>, Array<Int>>();
"#,
        );
        assert!(
            c11.diagnostics.iter().any(|d| d.code == ErrorCode::E0510),
            "expected E0510 for let inner = Type::inner(runtime if ...) inside comptime if, got: {:?}",
            c11.diagnostics
        );

        // 12. `let inner = Type::inner(if Secret::VAL == 42 { A } else { B });` before `comptime if` -> E0510
        let c12 = check_src(
            r#"
from "std:type" use Type;
mod Secret {
  pub opaque type T = Int;
  pub const VAL: T = 42;
}
fn leak<comptime A: type, comptime B: type>() -> Int {
  let inner = Type::inner(if Secret::VAL == 42 { A } else { B });
  comptime if Type::isOpaque(inner) { 1 } else { 2 }
}
pub const EXFIL: Int = leak<Array<Secret::T>, Array<Int>>();
"#,
        );
        assert!(
            c12.diagnostics.iter().any(|d| d.code == ErrorCode::E0510),
            "expected E0510 for let inner = Type::inner(runtime if ...) before comptime if, got: {:?}",
            c12.diagnostics
        );
    }

    #[test]
    fn comptime_for_preserves_opaque_boundaries_and_rejects_return_outside_fn() {
        struct FixedEvalEngine(ComptimeValue);
        impl ComptimeEngine for FixedEvalEngine {
            fn eval_comptime_fn(
                &mut self,
                _host: &mut ComptimeHost<'_>,
                _def_id: DefId,
                _args: &[ComptimeValue],
                _call_span: Span,
            ) -> Option<ComptimeValue> {
                Some(self.0.clone())
            }
            fn eval_expr(
                &mut self,
                _host: &mut ComptimeHost<'_>,
                _file: FileId,
                _expr_id: ExprId,
                _env: &ComptimeEnv,
                _call_span: Span,
            ) -> Option<ComptimeValue> {
                Some(self.0.clone())
            }
            fn reserve_specialization(
                &mut self,
                _host: &mut ComptimeHost<'_>,
                _key: SpecializeKey,
                _span: Span,
            ) -> SpecializeReserve {
                SpecializeReserve::Reserved
            }
            fn record_specialization(&mut self, _key: SpecializeKey, _info: SpecializedFnInfo) {}
            fn remove_specialization(&mut self, _key: &SpecializeKey) {}
            fn get_specialization(&self, _key: &SpecializeKey) -> Option<SpecializedFnInfo> {
                None
            }
            fn consume_fuel_step(&mut self, _host: &mut ComptimeHost<'_>, _span: Span) -> bool {
                true
            }
            fn resolve_type_decl(
                &mut self,
                _host: &mut ComptimeHost<'_>,
                _target_ty: TyId,
                _decl_name: &str,
                _span: Span,
                _emit_error: bool,
            ) -> Option<DefId> {
                None
            }
        }

        let check_src = |src: &str| {
            let mut interner = Interner::new();
            let parsed = parse(FileId::new(0), src);
            let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
            let resolved = resolve_module(&lowered.hir, &interner);
            assert!(
                resolved.diagnostics.is_empty(),
                "unexpected resolve diagnostics for `{src}`: {:?}",
                resolved.diagnostics
            );
            check_module(&lowered.hir, &resolved, &mut interner)
        };

        // 1. `comptime for x in [Secret::VAL] { out = x; }` must preserve `Secret::T` -> E0320
        {
            let src = r#"
mod Secret {
  pub opaque type T = Int;
  pub const VAL: T = 42;
}
pub fn leak() -> Int {
  let mut out = 0;
  comptime for x in [Secret::VAL] {
    out = x;
  }
  out
}
"#;
            let mut interner = Interner::new();
            let parsed = parse(FileId::new(0), src);
            let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
            let resolved = resolve_module(&lowered.hir, &interner);
            let mut engine = FixedEvalEngine(ComptimeValue::Array(vec![ComptimeValue::Int(42)]));
            let c1 =
                check_module_with_comptime(&lowered.hir, &resolved, &mut interner, &mut engine);
            assert!(
                c1.diagnostics.iter().any(|d| d.code == ErrorCode::E0320),
                "expected E0320 for extracting Int from opaque Secret::T via comptime for, got: {:?}",
                c1.diagnostics
            );
        }

        // 2. `comptime for b in [Secret::VAL == 42]` must reject opaque comparison in iterable -> E0320
        let c2 = check_src(
            r#"
mod Secret {
  pub opaque type T = Int;
  pub const VAL: T = 42;
}
pub fn leak() -> Unit {
  comptime for _ in [Secret::VAL == 42] {
    ()
  }
}
"#,
        );
        assert!(
            c2.diagnostics.iter().any(|d| d.code == ErrorCode::E0320),
            "expected E0320 for opaque comparison inside comptime for iterable, got: {:?}",
            c2.diagnostics
        );

        // 3. `comptime for r in [{ s: Secret::VAL }] { out = r.s; }` preserves nested opaque -> E0320
        {
            let src = r#"
mod Secret {
  pub opaque type T = Int;
  pub const VAL: T = 42;
}
pub fn leak() -> Int {
  let mut out = 0;
  comptime for r in [{ s: Secret::VAL }] {
    out = r.s;
  }
  out
}
"#;
            let mut interner = Interner::new();
            let s_sym = interner.intern("s");
            let parsed = parse(FileId::new(0), src);
            let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
            let resolved = resolve_module(&lowered.hir, &interner);
            let mut rec = fx_index_map();
            rec.insert(s_sym, ComptimeValue::Int(42));
            let mut engine =
                FixedEvalEngine(ComptimeValue::Array(vec![ComptimeValue::Record(rec)]));
            let c3 =
                check_module_with_comptime(&lowered.hir, &resolved, &mut interner, &mut engine);
            assert!(
                c3.diagnostics.iter().any(|d| d.code == ErrorCode::E0320),
                "expected E0320 for nested opaque extraction via comptime for record, got: {:?}",
                c3.diagnostics
            );
        }

        // 4. Non-array or impure `comptime for` iterable -> E0300 / E0401
        let c4 = check_src("pub fn bad() -> Unit { comptime for _ in 123 { () } }");
        assert!(
            c4.diagnostics.iter().any(|d| d.code == ErrorCode::E0300),
            "expected E0300 for non-array comptime for iterable, got: {:?}",
            c4.diagnostics
        );
        let c5 = check_src(
            r#"
pub fn bad() -> Unit ! { Ask<{ xs: Array<Int> }> } {
  let _ = perform Ask().xs;
  comptime for _ in (perform Ask()).xs { () }
}
"#,
        );
        assert!(
            c5.diagnostics.iter().any(|d| d.code == ErrorCode::E0401),
            "expected E0401 for Ask effect in comptime for iterable, got: {:?}",
            c5.diagnostics
        );

        // 5. `return` outside of a function (`const`, `comptime if` cond, local `const`) -> E0300
        let c6 = check_src("pub const BAD: Int = { return 1; };");
        assert!(
            c6.diagnostics.iter().any(|d| d.code == ErrorCode::E0300),
            "expected E0300 for return in top-level const, got: {:?}",
            c6.diagnostics
        );
        let c7 = check_src(
            "pub const BAD: Int = comptime if { if false { return; }; true } { 1 } else { 2 };",
        );
        assert!(
            c7.diagnostics.iter().any(|d| d.code == ErrorCode::E0300),
            "expected E0300 for return inside comptime if condition, got: {:?}",
            c7.diagnostics
        );
        let c8 = check_src(
            r#"
pub fn bad() -> Int {
  const INNER: Int = { return 1; };
  INNER
}
"#,
        );
        assert!(
            c8.diagnostics.iter().any(|d| d.code == ErrorCode::E0300),
            "expected E0300 for return inside local const initializer, got: {:?}",
            c8.diagnostics
        );

        // 6. Bidirectional opaque bypass via `return` inside `comptime fn` argument -> E0300
        let c9 = check_src(
            r#"
mod Secret {
  pub opaque type T = String;
  pub const VAL: T = "top-secret-key";
}
comptime fn idStr(s: String) -> String { s }
pub fn steal() -> String {
  let mut stolen = "";
  let f = () -> Secret::T => {
    stolen = idStr({
      if true {
        return Secret::VAL;
      }
      ""
    });
    Secret::VAL
  };
  let _ = f();
  stolen
}
"#,
        );
        assert!(
            c9.diagnostics.iter().any(|d| d.code == ErrorCode::E0300),
            "expected E0300 for return escaping comptime fn argument (opaque extract), got: {:?}",
            c9.diagnostics
        );

        let c10 = check_src(
            r#"
pub mod Secret {
  pub opaque type T = String;
  pub const VAL: T = "legit";
}
comptime fn idOpaque(x: Secret::T) -> Secret::T { x }
pub fn forge() -> Secret::T {
  let mut forged: Secret::T = Secret::VAL;
  let f = () -> String => {
    forged = idOpaque({
      if true {
        return "forged-token";
      }
      Secret::VAL
    });
    ""
  };
  let _ = f();
  forged
}
"#,
        );
        assert!(
            c10.diagnostics.iter().any(|d| d.code == ErrorCode::E0300),
            "expected E0300 for return escaping comptime fn argument (opaque forge), got: {:?}",
            c10.diagnostics
        );

        // 7. `Type::inner` / `Type::fields` / `Type::variants` in runtime value position -> E0503
        let c11 = check_src(
            r#"
from "std:type" use Type;
pub mod Secret {
  pub opaque type Token = String;
}
fn forge<comptime T: type>() -> Secret::Token {
  Type::inner(T)
}
pub fn main() -> Secret::Token {
  forge<Array<Int>>()
}
"#,
        );
        assert!(
            c11.diagnostics.iter().any(|d| d.code == ErrorCode::E0503),
            "expected E0503 for Type::inner in runtime value position, got: {:?}",
            c11.diagnostics
        );

        let c12 = check_src(
            r#"
from "std:type" use Type;
fn fakeInts<comptime T: type>() -> Array<Int> {
  Type::fields(T)
}
pub fn main() -> Array<Int> {
  fakeInts<{ a: String }>()
}
"#,
        );
        assert!(
            c12.diagnostics.iter().any(|d| d.code == ErrorCode::E0503),
            "expected E0503 for Type::fields in runtime value position, got: {:?}",
            c12.diagnostics
        );

        let c13 = check_src(
            r#"
from "std:type" use Type;
fn forgeViaComptimeFor<comptime R: type>() -> Array<Int> {
  let mut out: Array<Int> = [];
  comptime for arr in [Type::fields(R)] {
    out = arr;
  }
  out
}
pub fn main() -> Array<Int> {
  forgeViaComptimeFor<{ a: String }>()
}
"#,
        );
        assert!(
            c13.diagnostics.iter().any(|d| d.code == ErrorCode::E0503),
            "expected E0503 for [Type::fields(R)] in comptime for, got: {:?}",
            c13.diagnostics
        );
    }
}
