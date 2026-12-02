//! Bidirectional type inference, generic instantiation, Rémy row spread/field/variant
//! checking, opaque boundary enforcement, guarded recursion check, and TIR construction.

mod builtins;
mod comptime;
mod decls;
mod effects;
mod expr;
mod lower_ty;
mod pat;
mod pred;
mod specialize;

use yuzu_base::{
    FileId, FxIndexMap, FxIndexSet, Interner, Span, Symbol, fx_index_map, fx_index_set,
};
use yuzu_diagnostics::Diagnostic;
use yuzu_hir::*;
use yuzu_resolve::{
    DefId, DefKind, LocalId, ResolvedFile, ResolvedProject, ScopeOwner, TypeParamId,
};

use crate::abi::{FnRuntimeAbi, FnScheme};
use crate::comptime_api::{
    ComptimeEngine, ComptimeEnv, ComptimeHost, NoopComptimeEngine, SpecializationCache,
    SpecializeKey, SpecializeReserve,
};
use crate::reflect::{ReflectEnv, resolve_type_decl};
use crate::tir::{
    TirConst, TirExpr, TirExprKind, TirFn, TirItem, TirModule, TirMutVisitor, TirProject,
    TirReexport, walk_expr_mut,
};
use crate::ty::{EffectTail, RowKind, RowTail, RowVarId, TyId, TyInterner};
use crate::unify::{UnifyCtx, UnifyTable};

/// Output of type checking a single resolved module.
#[derive(Clone, Debug)]
pub struct CheckOutput {
    pub tys: TyInterner,
    pub tir: TirModule,
    pub diagnostics: Vec<Diagnostic>,
}

/// Open record row inference variable captured in ambient `Ask` effects.
#[derive(Copy, Clone, Debug)]
pub(super) struct AskCapture {
    pub rv: RowVarId,
    pub span: Span,
    /// True when originating from a direct `perform Ask()` expression, which may only project
    /// known closed fields and cannot materialize an open polymorphic `..R` record value.
    pub from_perform_ask: bool,
}

/// Ambient effect & async context tracked per function / closure / `provide` / `try` / top-level scope.
#[derive(Clone, Debug)]
pub(super) struct AmbientEffects {
    /// Required `Ask` record fields accumulated in the current scope.
    ask_fields: FxIndexMap<Symbol, (TyId, Span)>,
    /// Known `Ask` field types from enclosing function signature or `provide` block
    /// (allows immediate method/field/async-call resolution on `perform Ask()` destructuring).
    known_ask_fields: FxIndexMap<Symbol, TyId>,
    /// Open polymorphic `Ask` record tails required in this scope (`Ask<{ ..R }>`).
    ask_open_tails: Vec<(RowTail, Span)>,
    /// Open record row inference variables created by `perform Ask()` or calls in this scope.
    ask_capture_vars: Vec<AskCapture>,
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
    /// External opaque `Task` error types propagated via `await Task<T, OpaqueErr>`.
    throw_opaque_tys: Vec<(TyId, Span)>,
    /// Abstract effect row tails (`..E` / `..?e`) propagated from called functions.
    poly_tails: Vec<(EffectTail, Span)>,
    /// Whether `await` is allowed in this scope (`async fn`, `async` closure, or file-root top-level statements).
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
            throw_opaque_tys: Vec::new(),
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
    let mut noop = NoopComptimeEngine;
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
        top_level_stmts: Vec::new(),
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
    let mut noop = NoopComptimeEngine;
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
        type_row_constraints: fx_index_map(),
        type_unguarded_params: fx_index_map(),
        diagnostics: Vec::new(),
        next_spec_def_id,
        comptime_fns: fx_index_set(),
        comptime_type_fns: fx_index_map(),
        ctfe_fns: fx_index_map(),
        ctfe_consts: fx_index_map(),
        specializations: SpecializationCache::new(comptime.max_specializations()),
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
            comptime,
            local_tys: fx_index_map(),
            local_fn_abis: fx_index_map(),
            body: BodyCtx::for_file(file_id),
            spec: SpecState::new(next_synth_local),
            decls: DeclTable::new(),
        };

        checker.collect_type_decls(&hir.root_items);
        checker.check_guarded_recursion();
        checker.collect_signatures(&hir.root_items);
        // Pre-check all `comptime fn` definitions so their normalized TIR is ready before
        // any `const` or runtime item invokes CTFE (regardless of declaration order).
        checker.check_comptime_fn_defs(&hir.root_items);
        let mut tir_items = checker.check_items(&hir.root_items);
        let top_level_stmts = checker.check_root_stmts(&hir.root_stmts);
        let spec_fns = std::mem::take(&mut checker.spec.specialized_fns);
        for mut sf in spec_fns {
            checker.normalize_tir_expr(&mut sf.body);
            tir_items.push(TirItem::Fn(sf));
        }
        let mut comptime_fns = std::mem::take(&mut checker.decls.comptime_tir_fns);
        for cf in &mut comptime_fns {
            checker.normalize_tir_expr(&mut cf.body);
        }

        let mut norm_locals = fx_index_map();
        for (&lid, &lty) in checker
            .decls
            .prechecked_local_tys
            .iter()
            .chain(checker.local_tys.iter())
        {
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
                top_level_stmts,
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
    /// Per-`TypeAlias` / `OpaqueType` formal row-parameter kind and effect constraints solved
    /// to a monotone fixpoint so callers (even outside opaque defining scopes) infer exact kinds.
    pub(crate) type_row_constraints: FxIndexMap<DefId, CollectedRowConstraints>,
    /// Per-`TypeAlias` / `OpaqueType` parameter indices that appear in an unguarded position,
    /// solved to a monotone fixpoint so constructor-guarded generic wrappers permit recursion.
    pub(crate) type_unguarded_params: FxIndexMap<DefId, FxIndexSet<usize>>,
    pub(crate) diagnostics: Vec<Diagnostic>,
    pub(crate) next_spec_def_id: u32,
    pub(crate) comptime_fns: FxIndexSet<DefId>,
    pub(crate) comptime_type_fns: FxIndexMap<DefId, (FileId, ItemId)>,
    /// Type-checked function TIR available for direct CTFE evaluation in `yuzu_comptime`.
    pub(crate) ctfe_fns: FxIndexMap<DefId, TirFn>,
    /// Type-checked constant TIR available for direct CTFE evaluation in `yuzu_comptime`.
    pub(crate) ctfe_consts: FxIndexMap<DefId, TirConst>,
    /// Project-wide specialization cache enforcing `max_specializations`.
    pub(crate) specializations: SpecializationCache,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct CollectedRowConstraints {
    pub(super) param_lacks: FxIndexMap<TypeParamId, FxIndexSet<Symbol>>,
    pub(super) row_kinds: FxIndexMap<TypeParamId, RowKind>,
    pub(super) effect_params: FxIndexSet<TypeParamId>,
    pub(super) container_effect_params: FxIndexSet<TypeParamId>,
    /// Canonical top element `⊤` of the per-param kind lattice; whenever a param enters
    /// `error_row_params`, its entries in `row_kinds`/`effect_params`/`container_effect_params`
    /// are cleared so fixpoint iteration is strictly monotone and guaranteed to terminate.
    pub(super) error_row_params: FxIndexSet<TypeParamId>,
}

struct RowConstraintAcc {
    span: Span,
    emit_diagnostics: bool,
    direct_conflicts: FxIndexSet<TypeParamId>,
    out: CollectedRowConstraints,
    seen: FxIndexSet<(TyId, bool, u8)>,
    visited_aliases: FxIndexSet<(DefId, bool, u8)>,
}

type SpecSccEntry = (SpecializeKey, DefId, usize);
type SpecSccFrame = (u32, u32, Vec<SpecSccEntry>);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum AliasTargetState {
    InProgress,
    Resolved(TyId),
}

/// Per-body checking context swapped as a single unit across nested items and specialization.
pub(crate) struct BodyCtx {
    pub(crate) transparent_scopes: FxIndexSet<ScopeOwner>,
    /// Caller-site lexical scope stack governing `Type::hasDecl`, `Type::callDecl`, and `std:json`
    /// declaration lookup. Inherited by specialized `fn<comptime T: type>` templates without
    /// expanding their `transparent_scopes` (opaque encapsulation stays bound to the defining module).
    pub(crate) reflect_caller_scopes: FxIndexSet<ScopeOwner>,
    pub(crate) current_param_lacks: FxIndexMap<TypeParamId, FxIndexSet<Symbol>>,
    pub(crate) current_row_kinds: FxIndexMap<TypeParamId, RowKind>,
    pub(crate) current_effect_params: FxIndexSet<TypeParamId>,
    current_ret_ty: Option<TyId>,
    loop_depth: u32,
    ambient: AmbientEffects,
    pub(crate) comptime_env: ComptimeEnv,
    in_comptime_fn_def: bool,
    /// Deferred `Dict<K, V>` key validity checks flushed at the end of each checked body while
    /// its `transparent_scopes` are still active.
    pending_dict_key_checks: Vec<(TyId, Span)>,
}

impl BodyCtx {
    fn new(transparent_scopes: FxIndexSet<ScopeOwner>) -> Box<Self> {
        let reflect_caller_scopes = transparent_scopes.clone();
        Self::with_reflect_scopes(transparent_scopes, reflect_caller_scopes)
    }

    fn with_reflect_scopes(
        transparent_scopes: FxIndexSet<ScopeOwner>,
        reflect_caller_scopes: FxIndexSet<ScopeOwner>,
    ) -> Box<Self> {
        Box::new(Self {
            transparent_scopes,
            reflect_caller_scopes,
            current_param_lacks: fx_index_map(),
            current_row_kinds: fx_index_map(),
            current_effect_params: fx_index_set(),
            current_ret_ty: None,
            loop_depth: 0,
            ambient: AmbientEffects::new(false, false),
            comptime_env: ComptimeEnv::new(),
            in_comptime_fn_def: false,
            pending_dict_key_checks: Vec::new(),
        })
    }

    fn inherit_scopes(&self) -> Box<Self> {
        Self::with_reflect_scopes(
            self.transparent_scopes.clone(),
            self.reflect_caller_scopes.clone(),
        )
    }

    fn for_file(file_id: FileId) -> Box<Self> {
        let mut scopes = fx_index_set();
        scopes.insert(ScopeOwner::File(file_id));
        Self::new(scopes)
    }
}

/// Specialization depth, synthetic `LocalId` allocator, and SCC fixpoint tracking.
pub(crate) struct SpecState {
    pub(crate) specialized_fns: Vec<TirFn>,
    pub(crate) next_synth_local: u32,
    depth: u32,
    scc_stack: Vec<SpecSccFrame>,
    effect_barrier_depth: u32,
    barrier_depth_by_def: FxIndexMap<DefId, u32>,
    hit_unfinalized: bool,
}

impl SpecState {
    fn new(next_synth_local: u32) -> Self {
        Self {
            specialized_fns: Vec::new(),
            next_synth_local,
            depth: 0,
            scc_stack: Vec::new(),
            effect_barrier_depth: 0,
            barrier_depth_by_def: fx_index_map(),
            hit_unfinalized: false,
        }
    }
}

/// Per-module type declaration and on-demand pre-check caches.
pub(crate) struct DeclTable {
    alias_exprs: FxIndexMap<DefId, (TypeExprId, Span)>,
    opaque_exprs: FxIndexMap<DefId, (TypeExprId, Span)>,
    recursive_aliases: FxIndexSet<DefId>,
    unguarded_bad: FxIndexSet<DefId>,
    alias_states: FxIndexMap<DefId, AliasTargetState>,
    same_file_item_by_def: FxIndexMap<DefId, ItemId>,
    pub(crate) checking_defs: FxIndexSet<DefId>,
    checked_defs: FxIndexSet<DefId>,
    prechecked_consts: FxIndexMap<DefId, TirConst>,
    prechecked_fns: FxIndexMap<DefId, TirFn>,
    prechecked_local_tys: FxIndexMap<LocalId, TyId>,
    comptime_tir_fns: Vec<TirFn>,
    in_type_def_pass: bool,
    pending_task_err_checks: Vec<(TyId, Span)>,
}

impl DeclTable {
    fn new() -> Self {
        Self {
            alias_exprs: fx_index_map(),
            opaque_exprs: fx_index_map(),
            recursive_aliases: fx_index_set(),
            unguarded_bad: fx_index_set(),
            alias_states: fx_index_map(),
            same_file_item_by_def: fx_index_map(),
            checking_defs: fx_index_set(),
            checked_defs: fx_index_set(),
            prechecked_consts: fx_index_map(),
            prechecked_fns: fx_index_map(),
            prechecked_local_tys: fx_index_map(),
            comptime_tir_fns: Vec::new(),
            in_type_def_pass: false,
            pending_task_err_checks: Vec::new(),
        }
    }
}

/// How [`Checker::with_isolated_frame`] persists locals allocated inside the frame into
/// `output_file`'s [`DeclTable::prechecked_local_tys`] without polluting the caller's active frame.
pub(super) enum IsolatedLocalRetention {
    /// Persist every local bound inside the frame (used when pre-checking an `output_file` item).
    PrecheckedOutputFile,
    /// Persist only synthetic locals (`>= synth_start`) emitted for a specialized function.
    SynthOutputFile(u32),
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
    pub(crate) comptime: &'a mut dyn ComptimeEngine,
    pub(crate) local_tys: FxIndexMap<LocalId, TyId>,
    /// Runtime Effect ABI preserved for local variables bound to effect-polymorphic function values.
    pub(crate) local_fn_abis: FxIndexMap<LocalId, FnRuntimeAbi>,
    pub(crate) body: Box<BodyCtx>,
    pub(crate) spec: SpecState,
    pub(crate) decls: DeclTable,
}

struct TirNormalizer<'a> {
    tys: &'a mut TyInterner,
    unify: &'a UnifyTable,
}

impl TirMutVisitor for TirNormalizer<'_> {
    fn visit_expr_mut(&mut self, expr: &mut TirExpr) {
        expr.ty = self.unify.normalize(self.tys, expr.ty);
        match &mut expr.kind {
            TirExprKind::Match { scrutinee_ty, .. } | TirExprKind::Try { scrutinee_ty, .. } => {
                *scrutinee_ty = self.unify.normalize(self.tys, *scrutinee_ty);
            }
            TirExprKind::Closure { params, .. } => {
                for (_, _, pty) in params {
                    *pty = self.unify.normalize(self.tys, *pty);
                }
            }
            _ => {}
        }
        walk_expr_mut(self, expr);
    }
}

impl<'a> Checker<'a> {
    pub(crate) fn with_comptime<R>(
        &mut self,
        f: impl FnOnce(&mut dyn ComptimeEngine, &mut ComptimeHost<'_>) -> R,
    ) -> R {
        let mut host = ComptimeHost {
            tir_fns: &self.state.ctfe_fns,
            tir_consts: &self.state.ctfe_consts,
            def_tys: &self.state.def_tys,
            resolved: self.resolved,
            tys: &mut self.state.tys,
            interner: self.interner,
            transparent_scopes: &self.body.transparent_scopes,
            reflect_caller_scopes: &self.body.reflect_caller_scopes,
            diagnostics: &mut self.state.diagnostics,
        };
        f(self.comptime, &mut host)
    }

    pub(crate) fn resolve_type_decl(
        &mut self,
        target_ty: TyId,
        decl_name: &str,
        span: Span,
        emit_error: bool,
    ) -> Option<DefId> {
        let mut env = ReflectEnv {
            resolved: self.resolved,
            tys: &mut self.state.tys,
            interner: self.interner,
            caller_scopes: &self.body.reflect_caller_scopes,
            diagnostics: &mut self.state.diagnostics,
        };
        resolve_type_decl(&mut env, target_ty, decl_name, span, emit_error)
    }

    pub(crate) fn reserve_specialization(
        &mut self,
        key: &SpecializeKey,
        span: Span,
    ) -> SpecializeReserve {
        self.state
            .specializations
            .reserve(key, span, &mut self.state.diagnostics)
    }

    /// Run `f` with a heap-allocated [`BodyCtx`] pointer swap to keep deep recursion frames small.
    pub(super) fn with_body_ctx<R>(
        &mut self,
        next: Box<BodyCtx>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> (R, Box<BodyCtx>) {
        let prev = std::mem::replace(&mut self.body, next);
        let res = f(self);
        let inner = std::mem::replace(&mut self.body, prev);
        (res, inner)
    }

    /// Run `f` inside an isolated module view, fresh [`BodyCtx`], and isolated local tables in a
    /// single heap-backed frame (prevents stack blow-up at deep recursive specialization depth).
    pub(super) fn with_isolated_frame<R>(
        &mut self,
        hir: &'a ModuleHir,
        rf: &'a ResolvedFile,
        next_body: Box<BodyCtx>,
        retention: IsolatedLocalRetention,
        f: impl FnOnce(&mut Self) -> R,
    ) -> (R, Box<BodyCtx>) {
        let prev_hir = self.hir;
        let prev_rf = self.rf;
        let prev_body = std::mem::replace(&mut self.body, next_body);
        let prev_locals = Box::new((
            std::mem::take(&mut self.local_tys),
            std::mem::take(&mut self.local_fn_abis),
        ));
        self.hir = hir;
        self.rf = rf;

        let res = f(self);

        let (prev_tys, prev_abis) = *prev_locals;
        let new_tys = std::mem::replace(&mut self.local_tys, prev_tys);
        self.local_fn_abis = prev_abis;
        // Persist output-file locals into `DeclTable::prechecked_local_tys` rather than merging
        // into the caller's active `self.local_tys`, because `LocalId` is numbered per file and
        // the caller may be inspecting a different file's template during cross-file specialization.
        match retention {
            IsolatedLocalRetention::PrecheckedOutputFile => {
                for (lid, lty) in new_tys {
                    self.decls.prechecked_local_tys.entry(lid).or_insert(lty);
                }
            }
            IsolatedLocalRetention::SynthOutputFile(synth_start) => {
                for (lid, lty) in new_tys {
                    if lid.0 >= synth_start {
                        self.decls.prechecked_local_tys.insert(lid, lty);
                    }
                }
            }
        }
        self.hir = prev_hir;
        self.rf = prev_rf;
        let inner_body = std::mem::replace(&mut self.body, prev_body);
        (res, inner_body)
    }

    pub(super) fn with_transparent_scope<R>(
        &mut self,
        scope: ScopeOwner,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let inserted_t = self.body.transparent_scopes.insert(scope);
        let inserted_r = self.body.reflect_caller_scopes.insert(scope);
        let res = f(self);
        if inserted_t {
            self.body.transparent_scopes.shift_remove(&scope);
        }
        if inserted_r {
            self.body.reflect_caller_scopes.shift_remove(&scope);
        }
        res
    }

    pub(crate) fn with_cleared_transparent_scopes<R>(
        &mut self,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let prev = std::mem::take(&mut self.body.transparent_scopes);
        let res = f(self);
        self.body.transparent_scopes = prev;
        res
    }

    pub(super) fn with_loop<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        self.body.loop_depth += 1;
        let res = f(self);
        self.body.loop_depth -= 1;
        res
    }

    fn with_ambient<R>(
        &mut self,
        ambient: AmbientEffects,
        f: impl FnOnce(&mut Self) -> R,
    ) -> (R, AmbientEffects) {
        let prev = std::mem::replace(&mut self.body.ambient, ambient);
        let res = f(self);
        let inner = std::mem::replace(&mut self.body.ambient, prev);
        (res, inner)
    }

    pub(super) fn with_effect_barrier<R>(
        &mut self,
        span: Span,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        self.spec.effect_barrier_depth += 1;
        self.push_scc_frame();
        let res = f(self);
        self.pop_and_finalize_scc_frame(span);
        self.spec.effect_barrier_depth -= 1;
        res
    }

    pub(crate) fn expand_head(&mut self, ty: TyId) -> TyId {
        crate::ty::HeadExpander::transparent(&self.body.transparent_scopes).expand(
            &mut self.state.tys,
            &self.unify,
            ty,
        )
    }

    pub(crate) fn unify(&mut self, expected: TyId, actual: TyId, span: Span) {
        let ctx = UnifyCtx {
            interner: self.interner,
            transparent_scopes: &self.body.transparent_scopes,
            param_lacks: &self.body.current_param_lacks,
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

    pub(crate) fn unify_in_container(&mut self, expected: TyId, actual: TyId, span: Span) {
        self.unify.enter_container_depth();
        self.unify(expected, actual, span);
        self.unify.exit_container_depth();
    }

    pub(super) fn normalize_tir_expr(&mut self, expr: &mut TirExpr) {
        let mut normalizer = TirNormalizer {
            tys: &mut self.state.tys,
            unify: &self.unify,
        };
        normalizer.visit_expr_mut(expr);
    }

    pub(super) fn normalize_tir_stmt(&mut self, stmt: &mut crate::tir::TirStmt) {
        let mut normalizer = TirNormalizer {
            tys: &mut self.state.tys,
            unify: &self.unify,
        };
        normalizer.visit_stmt_mut(stmt);
    }
}

#[cfg(test)]
mod tests {
    use yuzu_base::FileId;
    use yuzu_diagnostics::ErrorCode;
    use yuzu_resolve::resolve_module;
    use yuzu_syntax::parse;

    use super::*;
    use crate::comptime_api::{ComptimeHost, ComptimeValue};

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
    fn effect_abi_soundness_and_generic_recursive_termination() {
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
            fn eval_tir(
                &mut self,
                _host: &mut ComptimeHost<'_>,
                _expr: &TirExpr,
                _env: &ComptimeEnv,
                _call_span: Span,
            ) -> Option<ComptimeValue> {
                Some(ComptimeValue::Int(1))
            }
            fn consume_fuel_step(&mut self, _host: &mut ComptimeHost<'_>, _span: Span) -> bool {
                true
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

        // Nested Opaque validation: valid underlying `Int(1)` succeeds; mismatched `String` fails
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

            let mut ok_engine = AdversarialEngine(ComptimeValue::Int(1));
            let ok_checked =
                check_module_with_comptime(&lowered.hir, &resolved, &mut interner, &mut ok_engine);
            assert!(
                ok_checked.diagnostics.is_empty(),
                "valid nested opaque underlying Int(1) must succeed, got: {:?}",
                ok_checked.diagnostics
            );

            let mut bad_engine = AdversarialEngine(ComptimeValue::String("wrong".to_owned()));
            let bad_checked =
                check_module_with_comptime(&lowered.hir, &resolved, &mut interner, &mut bad_engine);
            assert!(
                bad_checked
                    .diagnostics
                    .iter()
                    .any(|d| d.code == ErrorCode::E0503),
                "mismatched underlying value for nested opaque must be rejected with E0503, got: {:?}",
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
            fn eval_tir(
                &mut self,
                _host: &mut ComptimeHost<'_>,
                _expr: &TirExpr,
                _env: &ComptimeEnv,
                _call_span: Span,
            ) -> Option<ComptimeValue> {
                Some(self.0.clone())
            }
            fn consume_fuel_step(&mut self, _host: &mut ComptimeHost<'_>, _span: Span) -> bool {
                true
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

    #[test]
    fn is_concrete_ty_normalizes_row_and_row_tail_generic_args() {
        use crate::ty::{GenericArg, RecordRow, TyKind, VariantRow};

        let mut interner = Interner::new();
        let file = FileId::new(0);
        let parsed = parse(file, "");
        let lowered = lower_file(file, &parsed.syntax(), &mut interner);
        let resolved = resolve_module(&lowered.hir, &interner);
        let rf = &resolved.files[&file];
        let mut hirs = fx_index_map();
        hirs.insert(file, &lowered.hir);

        let mut state = ProjectTypeState {
            tys: TyInterner::new(),
            def_tys: fx_index_map(),
            fn_schemes: fx_index_map(),
            type_row_constraints: fx_index_map(),
            type_unguarded_params: fx_index_map(),
            diagnostics: Vec::new(),
            next_spec_def_id: 1,
            comptime_fns: fx_index_set(),
            comptime_type_fns: fx_index_map(),
            ctfe_fns: fx_index_map(),
            ctfe_consts: fx_index_map(),
            specializations: SpecializationCache::new(1_024),
        };
        let mut noop = NoopComptimeEngine;
        let mut checker = Checker {
            hirs: &hirs,
            output_file: file,
            hir: &lowered.hir,
            resolved: &resolved,
            rf,
            interner: &mut interner,
            state: &mut state,
            unify: UnifyTable::new(),
            comptime: &mut noop,
            local_tys: fx_index_map(),
            local_fn_abis: fx_index_map(),
            body: BodyCtx::for_file(file),
            spec: SpecState::new(0),
            decls: DeclTable::new(),
        };

        let a_sym = checker.interner.intern("a");
        let rv_closed = checker.unify.fresh_row_var(RowKind::Record, fx_index_set());
        let open_rec = checker.state.tys.alloc(TyKind::Record(RecordRow::open(
            fx_index_map(),
            RowTail::Infer(rv_closed),
        )));
        let mut closed_fields = fx_index_map();
        closed_fields.insert(a_sym, checker.state.tys.int);
        let closed_rec = checker
            .state
            .tys
            .alloc(TyKind::Record(RecordRow::closed(closed_fields)));
        checker.unify(
            open_rec,
            closed_rec,
            Span::new(file, yuzu_base::TextRange::empty(0.into())),
        );

        // Linked RowTail::Infer(rv_closed) and RecordRow with linked tail must be concrete
        let alias_with_linked_tail = checker.state.tys.alloc(TyKind::Alias {
            def_id: DefId(0),
            args: vec![GenericArg::RowTail(RowTail::Infer(rv_closed))],
        });
        assert!(checker.is_concrete_ty(alias_with_linked_tail));

        let alias_with_linked_rec = checker.state.tys.alloc(TyKind::Alias {
            def_id: DefId(0),
            args: vec![GenericArg::RecordRow(RecordRow::open(
                fx_index_map(),
                RowTail::Infer(rv_closed),
            ))],
        });
        assert!(checker.is_concrete_ty(alias_with_linked_rec));

        // Unlinked RowTail::Infer and VariantRow with unlinked tail must NOT be concrete
        let rv_open = checker
            .unify
            .fresh_row_var(RowKind::Variant, fx_index_set());
        let alias_open_tail = checker.state.tys.alloc(TyKind::Alias {
            def_id: DefId(0),
            args: vec![GenericArg::RowTail(RowTail::Infer(rv_open))],
        });
        assert!(!checker.is_concrete_ty(alias_open_tail));

        let alias_open_var = checker.state.tys.alloc(TyKind::Alias {
            def_id: DefId(0),
            args: vec![GenericArg::VariantRow(VariantRow::open(
                fx_index_map(),
                RowTail::Infer(rv_open),
            ))],
        });
        assert!(!checker.is_concrete_ty(alias_open_var));
    }

    #[test]
    fn error_bearing_non_cyclic_alias_does_not_report_false_cycle() {
        let mut interner = Interner::new();
        let src = r#"
type Broken = MissingType;
pub fn useBroken(a: Broken, b: Broken) -> Broken { a }
"#;
        let parsed = parse(FileId::new(0), src);
        let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
        let resolved = resolve_module(&lowered.hir, &interner);
        let checked = check_module(&lowered.hir, &resolved, &mut interner);

        assert!(
            !checked
                .diagnostics
                .iter()
                .any(|d| d.code == ErrorCode::E0330),
            "non-cyclic error alias must not emit E0330: {:?}",
            checked.diagnostics
        );
    }
}
