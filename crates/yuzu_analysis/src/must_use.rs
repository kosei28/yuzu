//! Forward dataflow Must-Use static analysis for `Task<T, E>` (`E0430`).
//!
//! Ensures every `Task` value (or composite value containing a `Task`, or closure capturing
//! an unconsumed `Task`) is consumed on every normal control-flow path (via `await`, `return`,
//! function argument, or transfer), while allowing uncaught exception (`throw` / failing `await`)
//! edges to rely on the runtime `$yuzuSpawn` unhandled-rejection guard (spec §5.2, ADR-0005).

use yuzu_base::{FxIndexMap, FxIndexSet, Interner, Span, Symbol, fx_index_map, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_ty::{
    CanonTy, LocalId, ResolvedBinOp, RowTail, TirExpr, TirExprKind, TirItem, TirModule, TirPat,
    TirProject, TirStmt, TyId, TyInterner, TyKind,
};

/// Run `Task<T, E>` Must-Use analysis across all modules in a [`TirProject`].
#[must_use]
pub fn check_must_use_project(project: &TirProject, interner: &Interner) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    let mut tys = project.tys.clone();
    for &file_id in &project.order {
        if let Some(module) = project.modules.get(&file_id) {
            check_must_use_module_with_tys(module, &mut tys, interner, &mut diagnostics);
        }
    }
    diagnostics
}

/// Run `Task<T, E>` Must-Use analysis on a single [`TirModule`].
#[must_use]
pub fn check_must_use_module(
    module: &TirModule,
    tys: &TyInterner,
    interner: &Interner,
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    let mut tys_clone = tys.clone();
    check_must_use_module_with_tys(module, &mut tys_clone, interner, &mut diagnostics);
    diagnostics
}

fn check_must_use_module_with_tys(
    module: &TirModule,
    tys: &mut TyInterner,
    interner: &Interner,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let mut checker = MustUseChecker {
        module,
        tys,
        interner,
        diagnostics,
        active_scopes: Vec::new(),
        local_scope_depth: fx_index_map(),
        local_names: fx_index_map(),
        loop_stack: Vec::new(),
        try_stack: Vec::new(),
        current_return_carry: TaskCarry::None,
        suppress_diagnostics: false,
    };
    checker.walk_items(&module.items);
}

/// Expand `TyKind::Alias` and `TyKind::Opaque` so pattern destructuring, `for`, field access,
/// and record spread inspect the underlying structural container type.
fn expand_container_ty(tys: &mut TyInterner, mut ty: TyId) -> TyId {
    for _ in 0..64 {
        match tys.get(ty).clone() {
            TyKind::Alias { def_id, args } => {
                if let Some(info) = tys.alias_defs.get(&def_id).cloned() {
                    ty = tys.substitute(info.target, &info.type_params, &args);
                } else {
                    break;
                }
            }
            TyKind::Opaque { def_id, args } => {
                if let Some(info) = tys.opaque_defs.get(&def_id).cloned() {
                    ty = tys.substitute(info.underlying, &info.type_params, &args);
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    ty
}

/// Returns `true` if `ty` is `Task<T, E>` or structurally contains a `Task<T, E>`
/// (including through tuples, arrays, dicts, records, variants, aliases, and opaque types).
pub fn contains_task(tys: &mut TyInterner, ty: TyId) -> bool {
    let mut seen = fx_index_set();
    contains_task_inner(tys, ty, &mut seen, 0)
}

fn contains_task_inner(
    tys: &mut TyInterner,
    ty: TyId,
    seen: &mut FxIndexSet<CanonTy>,
    depth: u32,
) -> bool {
    if depth >= 64 {
        return false;
    }
    let key = tys.canonical_key(ty, 8);
    if !seen.insert(key.clone()) {
        return false;
    }
    let res = match tys.get(ty).clone() {
        TyKind::Task { .. } => true,
        TyKind::Tuple(elems) => elems
            .into_iter()
            .any(|e| contains_task_inner(tys, e, seen, depth + 1)),
        TyKind::Array(elem) => contains_task_inner(tys, elem, seen, depth + 1),
        TyKind::Dict(k, v) => {
            contains_task_inner(tys, k, seen, depth + 1)
                || contains_task_inner(tys, v, seen, depth + 1)
        }
        TyKind::Record(row) => row
            .fields
            .values()
            .any(|&v| contains_task_inner(tys, v, seen, depth + 1)),
        TyKind::Variant(row) => row
            .cases
            .values()
            .flatten()
            .any(|&v| contains_task_inner(tys, v, seen, depth + 1)),
        TyKind::Alias { def_id, args } => {
            if let Some(info) = tys.alias_defs.get(&def_id).cloned() {
                let expanded = tys.substitute(info.target, &info.type_params, &args);
                contains_task_inner(tys, expanded, seen, depth + 1)
            } else {
                false
            }
        }
        TyKind::Opaque { def_id, args } => {
            // Safest default (docs/design/effects-and-async.md §4.1): opaque wrappers over Task are also must-use
            if let Some(info) = tys.opaque_defs.get(&def_id).cloned() {
                let expanded = tys.substitute(info.underlying, &info.type_params, &args);
                contains_task_inner(tys, expanded, seen, depth + 1)
            } else {
                false
            }
        }
        TyKind::Unit
        | TyKind::Never
        | TyKind::Bool
        | TyKind::Int
        | TyKind::Float
        | TyKind::BigInt
        | TyKind::String
        | TyKind::Fn { .. }
        | TyKind::Extern { .. }
        | TyKind::Unknown
        | TyKind::Param(_)
        | TyKind::Infer(_)
        | TyKind::Error => false,
    };
    seen.shift_remove(&key);
    res
}

/// Structured dynamic Must-Use obligation carried by values whose static type does NOT
/// itself contain `Task<T, E>` (e.g. a closure capturing an unconsumed `Task`, or a
/// tuple/record/variant containing such a closure).
#[derive(Clone, Debug, Default)]
enum TaskCarry {
    #[default]
    None,
    /// Value itself (or unknown part of it) carries a captured `Task` obligation.
    Opaque,
    /// Closure capturing an unconsumed `Task` (or returning a carried `Task`), storing the
    /// dynamic `TaskCarry` produced when the closure is invoked.
    Closure(Box<TaskCarry>),
    /// Element-wise dynamic carries for a tuple value.
    Tuple(Vec<TaskCarry>),
    /// Field-wise dynamic carries for a record value.
    Record {
        fields: FxIndexMap<Symbol, TaskCarry>,
        rest_opaque: bool,
    },
    /// Tag-wise dynamic carries for a variant value.
    Variant {
        cases: FxIndexMap<Symbol, TaskCarry>,
        any_opaque: bool,
    },
}

impl TaskCarry {
    fn is_non_empty(&self) -> bool {
        match self {
            Self::None => false,
            Self::Opaque | Self::Closure(_) => true,
            Self::Tuple(xs) => xs.iter().any(Self::is_non_empty),
            Self::Record {
                fields,
                rest_opaque,
            } => *rest_opaque || fields.values().any(Self::is_non_empty),
            Self::Variant { cases, any_opaque } => {
                *any_opaque || cases.values().any(Self::is_non_empty)
            }
        }
    }

    fn merge(a: Self, b: Self) -> Self {
        match (a, b) {
            (Self::None, x) | (x, Self::None) => x,
            (Self::Closure(r1), Self::Closure(r2)) => {
                Self::Closure(Box::new(Self::merge(*r1, *r2)))
            }
            (Self::Closure(r), Self::Opaque) | (Self::Opaque, Self::Closure(r)) => Self::Closure(r),
            (Self::Tuple(xs), Self::Tuple(ys)) if xs.len() == ys.len() => Self::Tuple(
                xs.into_iter()
                    .zip(ys)
                    .map(|(x, y)| Self::merge(x, y))
                    .collect(),
            ),
            (
                Self::Record {
                    mut fields,
                    rest_opaque,
                },
                Self::Record {
                    fields: f2,
                    rest_opaque: r2,
                },
            ) => {
                for (k, v2) in f2 {
                    if let Some(v1) = fields.shift_remove(&k) {
                        fields.insert(k, Self::merge(v1, v2));
                    } else {
                        fields.insert(k, v2);
                    }
                }
                Self::Record {
                    fields,
                    rest_opaque: rest_opaque || r2,
                }
            }
            (
                Self::Variant {
                    mut cases,
                    any_opaque,
                },
                Self::Variant {
                    cases: c2,
                    any_opaque: a2,
                },
            ) => {
                for (k, v2) in c2 {
                    if let Some(v1) = cases.shift_remove(&k) {
                        cases.insert(k, Self::merge(v1, v2));
                    } else {
                        cases.insert(k, v2);
                    }
                }
                Self::Variant {
                    cases,
                    any_opaque: any_opaque || a2,
                }
            }
            _ => Self::Opaque,
        }
    }

    fn call_return(self) -> Self {
        match self {
            Self::Closure(ret) => *ret,
            _ => Self::None,
        }
    }

    fn tuple_elem(&self, idx: usize) -> Self {
        match self {
            Self::Tuple(xs) => xs.get(idx).cloned().unwrap_or_default(),
            Self::Opaque => Self::Opaque,
            _ => Self::None,
        }
    }

    fn record_field(&self, name: Symbol) -> Self {
        match self {
            Self::Record {
                fields,
                rest_opaque,
            } => fields.get(&name).cloned().unwrap_or(if *rest_opaque {
                Self::Opaque
            } else {
                Self::None
            }),
            Self::Opaque => Self::Opaque,
            _ => Self::None,
        }
    }

    fn variant_payload(&self, tag: Symbol) -> Self {
        match self {
            Self::Variant { cases, any_opaque } => {
                cases.get(&tag).cloned().unwrap_or(if *any_opaque {
                    Self::Opaque
                } else {
                    Self::None
                })
            }
            Self::Opaque => Self::Opaque,
            _ => Self::None,
        }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum TaskState {
    Unconsumed,
    Consumed,
}

#[derive(Clone, Debug)]
struct LocalTrack {
    state: TaskState,
    span: Span,
    name: Option<Symbol>,
    carry: TaskCarry,
}

#[derive(Clone, Debug, Default)]
struct FlowState {
    locals: FxIndexMap<LocalId, LocalTrack>,
}

impl FlowState {
    fn mark_consumed(&mut self, lid: LocalId) {
        if let Some(track) = self.locals.get_mut(&lid) {
            track.state = TaskState::Consumed;
            track.carry = TaskCarry::None;
        }
    }

    fn merge_from(&mut self, other: &Self) {
        for (&lid, track) in &mut self.locals {
            if let Some(other_track) = other.locals.get(&lid) {
                match (track.state, other_track.state) {
                    (TaskState::Unconsumed, TaskState::Unconsumed) => {
                        track.carry =
                            TaskCarry::merge(track.carry.clone(), other_track.carry.clone());
                    }
                    (TaskState::Consumed, TaskState::Unconsumed) => {
                        track.state = TaskState::Unconsumed;
                        track.span = other_track.span;
                        track.carry = other_track.carry.clone();
                    }
                    (TaskState::Unconsumed, TaskState::Consumed) => {}
                    (TaskState::Consumed, TaskState::Consumed) => {
                        track.carry = TaskCarry::None;
                    }
                }
            }
        }
        // Preserve outer locals that became tracked/unconsumed only on the `other` branch
        // (e.g. `let mut f = dummy; if cond {} else { f = () => t; }`).
        for (&lid, other_track) in &other.locals {
            if !self.locals.contains_key(&lid) && other_track.state == TaskState::Unconsumed {
                self.locals.insert(lid, other_track.clone());
            }
        }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum ControlExit {
    /// Normal fallthrough to the next statement/expression.
    Normal,
    /// Diverged via `return`, `throw`, `break`, or `continue`.
    Diverges,
}

#[derive(Clone, Debug)]
struct LoopContext {
    /// Index into `active_scopes` where this loop's own locals begin.
    scope_base: usize,
    /// States recorded at `break` points inside this loop (merged into post-loop state).
    break_states: Vec<FlowState>,
    /// States recorded at `continue` points inside this loop (merged into next iteration).
    continue_states: Vec<FlowState>,
}

#[derive(Clone, Debug)]
struct TryContext {
    /// Index into `active_scopes` where this `try` body's own locals begin.
    scope_base: usize,
    /// `true` if any `catch` arm (guarded or unguarded) has a wildcard/ident pattern.
    may_catch_any: bool,
    /// Explicit variant tags matched by any `catch` arm (guarded or unguarded).
    may_caught_tags: FxIndexSet<Symbol>,
    /// `true` if an UNGUARDED `catch` arm has a wildcard/ident pattern (definitely catches all).
    must_catch_any: bool,
    /// Explicit variant tags definitely caught by UNGUARDED `catch` arms.
    must_caught_tags: FxIndexSet<Symbol>,
    /// Snapshots of outer-scope locals at `throw` points that may reach this `catch`.
    catch_entry_states: Vec<FlowState>,
}

#[derive(Clone, Debug, Default)]
struct CapturedOuter {
    /// Outer unconsumed locals read inside the closure/detach body.
    read_unconsumed: FxIndexMap<LocalId, LocalTrack>,
    /// Outer unconsumed locals overwritten (`target = ...`) inside the closure/detach body.
    assigned_unconsumed: FxIndexMap<LocalId, LocalTrack>,
}

fn collect_caught_tags(pat: &TirPat, catches_any: &mut bool, tags: &mut FxIndexSet<Symbol>) {
    match pat {
        TirPat::Wildcard | TirPat::Ident(_, _) => *catches_any = true,
        TirPat::Variant { tag, .. } => {
            tags.insert(*tag);
        }
        TirPat::Or(alts) => {
            for alt in alts {
                collect_caught_tags(alt, catches_any, tags);
            }
        }
        TirPat::Literal(_) | TirPat::Tuple(_) | TirPat::Record { .. } => {}
    }
}

struct MustUseChecker<'a> {
    module: &'a TirModule,
    tys: &'a mut TyInterner,
    interner: &'a Interner,
    diagnostics: &'a mut Vec<Diagnostic>,
    active_scopes: Vec<Vec<LocalId>>,
    /// Maps each local in the current function/closure to its declaring index in `active_scopes`.
    local_scope_depth: FxIndexMap<LocalId, usize>,
    /// Human-readable names of declared locals (for clear `E0430` messages on reassignment).
    local_names: FxIndexMap<LocalId, Symbol>,
    loop_stack: Vec<LoopContext>,
    try_stack: Vec<TryContext>,
    /// Accumulated dynamic `TaskCarry` returned via `return expr;` in the current closure/function.
    current_return_carry: TaskCarry,
    suppress_diagnostics: bool,
}

impl MustUseChecker<'_> {
    fn emit(&mut self, diag: Diagnostic) {
        if !self.suppress_diagnostics {
            self.diagnostics.push(diag);
        }
    }

    fn walk_items(&mut self, items: &[TirItem]) {
        for item in items {
            match item {
                TirItem::Mod(m) => self.walk_items(&m.items),
                TirItem::Const(c) => {
                    let mut state = FlowState::default();
                    self.current_return_carry = TaskCarry::None;
                    let _ = self.check_expr(&c.value, &mut state);
                }
                TirItem::Fn(f) => {
                    let mut state = FlowState::default();
                    let mut param_ids = Vec::new();
                    self.local_scope_depth.clear();
                    self.local_names.clear();
                    self.current_return_carry = TaskCarry::None;
                    for &(lid, name, pty) in &f.params {
                        self.local_scope_depth.insert(lid, 0);
                        self.local_names.insert(lid, name);
                        if contains_task(self.tys, pty) {
                            state.locals.insert(
                                lid,
                                LocalTrack {
                                    state: TaskState::Unconsumed,
                                    span: f.body.span,
                                    name: Some(name),
                                    carry: TaskCarry::None,
                                },
                            );
                            param_ids.push(lid);
                        }
                    }
                    self.active_scopes.push(param_ids);
                    let (exit, _) = self.check_expr(&f.body, &mut state);
                    let root_locals = self.active_scopes.pop().unwrap_or_default();
                    if exit == ControlExit::Normal {
                        self.report_unconsumed_in(&state, &root_locals);
                    }
                }
                TirItem::ExternBlock(_) => {}
            }
        }
    }

    /// Returns `(control_exit, dynamic_carry)` where `dynamic_carry` tracks closures (and
    /// composites containing closures) that captured an unconsumed `Task`.
    /// Statically-typed `Task`s are checked via `contains_task(self.tys, expr.ty)`.
    fn check_expr(&mut self, expr: &TirExpr, state: &mut FlowState) -> (ControlExit, TaskCarry) {
        match &expr.kind {
            TirExprKind::Local(lid) => {
                let carry = state
                    .locals
                    .get(lid)
                    .filter(|t| t.state == TaskState::Unconsumed)
                    .map(|t| t.carry.clone())
                    .unwrap_or_default();
                state.mark_consumed(*lid);
                (ControlExit::Normal, carry)
            }
            TirExprKind::Literal(_)
            | TirExprKind::DefRef(_)
            | TirExprKind::StdBuiltin(_)
            | TirExprKind::PerformAsk
            | TirExprKind::Error => (ControlExit::Normal, TaskCarry::None),
            TirExprKind::Variant { tag, payload } => {
                if let Some(p) = payload {
                    let (exit, p_carry) = self.check_expr(p, state);
                    if exit == ControlExit::Diverges {
                        return (ControlExit::Diverges, TaskCarry::None);
                    }
                    let out = if p_carry.is_non_empty() {
                        let mut cases = fx_index_map();
                        cases.insert(*tag, p_carry);
                        TaskCarry::Variant {
                            cases,
                            any_opaque: false,
                        }
                    } else {
                        TaskCarry::None
                    };
                    (ControlExit::Normal, out)
                } else {
                    (ControlExit::Normal, TaskCarry::None)
                }
            }
            TirExprKind::Record { spread, fields } => {
                let mut rec_fields = fx_index_map();
                let mut rest_opaque = false;
                if let Some(sp) = spread {
                    let (exit, sp_carry) = self.check_expr(sp, state);
                    if exit == ControlExit::Diverges {
                        return (ControlExit::Diverges, TaskCarry::None);
                    }
                    // Reject overwriting a statically-typed must-use `Task` field from spread
                    let sp_head = expand_container_ty(self.tys, sp.ty);
                    let sp_row = match self.tys.get(sp_head).clone() {
                        TyKind::Record(row) => Some(row),
                        _ => None,
                    };
                    let mut reported_fields = fx_index_set();
                    if let Some(row) = &sp_row {
                        for (fname, val) in fields {
                            if let Some(&prev_ty) = row.fields.get(fname)
                                && contains_task(self.tys, prev_ty)
                            {
                                reported_fields.insert(*fname);
                                let label = self.interner.resolve(*fname).to_owned();
                                self.emit(
                                    Diagnostic::error(
                                        ErrorCode::E0430,
                                        format!(
                                            "record spread overwrites must-use `Task` field `{label}` without consuming it"
                                        ),
                                    )
                                    .with_primary_label(val.span, "overwrites must-use `Task` field here"),
                                );
                            }
                        }
                    }
                    let field_may_exist_in_spread = |fname: Symbol| -> bool {
                        sp_row.as_ref().is_none_or(|row| {
                            row.fields.contains_key(&fname) || row.tail != RowTail::Closed
                        })
                    };
                    // Propagate dynamic carries from spread and reject overwriting dynamic carries
                    let overwritten: FxIndexSet<Symbol> =
                        fields.iter().map(|(fname, _)| *fname).collect();
                    match sp_carry {
                        TaskCarry::Record {
                            fields: sp_f,
                            rest_opaque: sp_r,
                        } => {
                            for (fname, val) in fields {
                                let overwrites_known =
                                    sp_f.get(fname).is_some_and(TaskCarry::is_non_empty);
                                let overwrites_opaque = sp_r && field_may_exist_in_spread(*fname);
                                if !reported_fields.contains(fname)
                                    && (overwrites_known || overwrites_opaque)
                                {
                                    reported_fields.insert(*fname);
                                    let label = self.interner.resolve(*fname).to_owned();
                                    self.emit(
                                        Diagnostic::error(
                                            ErrorCode::E0430,
                                            format!(
                                                "record spread overwrites must-use `Task` field `{label}` without consuming it"
                                            ),
                                        )
                                        .with_primary_label(
                                            val.span,
                                            "overwrites must-use `Task` field here",
                                        ),
                                    );
                                }
                            }
                            for (k, v) in sp_f {
                                if !overwritten.contains(&k) && v.is_non_empty() {
                                    rec_fields.insert(k, v);
                                }
                            }
                            rest_opaque |= sp_r;
                        }
                        TaskCarry::Opaque => {
                            for (fname, val) in fields {
                                if !reported_fields.contains(fname)
                                    && field_may_exist_in_spread(*fname)
                                {
                                    reported_fields.insert(*fname);
                                    let label = self.interner.resolve(*fname).to_owned();
                                    self.emit(
                                        Diagnostic::error(
                                            ErrorCode::E0430,
                                            format!(
                                                "record spread overwrites must-use `Task` field `{label}` without consuming it"
                                            ),
                                        )
                                        .with_primary_label(
                                            val.span,
                                            "overwrites must-use `Task` field here",
                                        ),
                                    );
                                }
                            }
                            rest_opaque = true;
                        }
                        _ => {}
                    }
                }
                for (fname, v) in fields {
                    let (exit, v_carry) = self.check_expr(v, state);
                    if exit == ControlExit::Diverges {
                        return (ControlExit::Diverges, TaskCarry::None);
                    }
                    if v_carry.is_non_empty() {
                        rec_fields.insert(*fname, v_carry);
                    } else {
                        rec_fields.shift_remove(fname);
                    }
                }
                let out = if rest_opaque || !rec_fields.is_empty() {
                    TaskCarry::Record {
                        fields: rec_fields,
                        rest_opaque,
                    }
                } else {
                    TaskCarry::None
                };
                (ControlExit::Normal, out)
            }
            TirExprKind::Array(xs) => {
                let mut any = false;
                for x in xs {
                    let (exit, x_carry) = self.check_expr(x, state);
                    any |= x_carry.is_non_empty();
                    if exit == ControlExit::Diverges {
                        return (ControlExit::Diverges, TaskCarry::None);
                    }
                }
                (
                    ControlExit::Normal,
                    if any {
                        TaskCarry::Opaque
                    } else {
                        TaskCarry::None
                    },
                )
            }
            TirExprKind::Tuple(xs) => {
                let mut elem_carries = Vec::with_capacity(xs.len());
                let mut any = false;
                for x in xs {
                    let (exit, x_carry) = self.check_expr(x, state);
                    any |= x_carry.is_non_empty();
                    elem_carries.push(x_carry);
                    if exit == ControlExit::Diverges {
                        return (ControlExit::Diverges, TaskCarry::None);
                    }
                }
                (
                    ControlExit::Normal,
                    if any {
                        TaskCarry::Tuple(elem_carries)
                    } else {
                        TaskCarry::None
                    },
                )
            }
            TirExprKind::Unary { expr: inner, .. }
            | TirExprKind::Await(inner)
            | TirExprKind::EffectAdapt { inner, .. } => {
                let (exit, inner_carry) = self.check_expr(inner, state);
                let out_carry = if matches!(expr.kind, TirExprKind::Await(_)) {
                    TaskCarry::None
                } else {
                    inner_carry
                };
                (exit, out_carry)
            }
            TirExprKind::Throw(inner) => {
                self.check_throw(inner, state);
                (ControlExit::Diverges, TaskCarry::None)
            }
            TirExprKind::Binary { op, lhs, rhs } => {
                let (l_exit, _) = self.check_expr(lhs, state);
                if l_exit == ControlExit::Diverges {
                    return (ControlExit::Diverges, TaskCarry::None);
                }
                if matches!(op, ResolvedBinOp::BoolAnd | ResolvedBinOp::BoolOr) {
                    // Short-circuit: `rhs` may be skipped, so merge only if `rhs` can complete normally.
                    let mut rhs_state = state.clone();
                    let (r_exit, _) = self.check_expr(rhs, &mut rhs_state);
                    if r_exit == ControlExit::Normal {
                        state.merge_from(&rhs_state);
                    }
                    return (ControlExit::Normal, TaskCarry::None);
                }
                let (r_exit, _) = self.check_expr(rhs, state);
                (r_exit, TaskCarry::None)
            }
            TirExprKind::Field { base, field } => {
                let (exit, base_carry) = self.check_expr(base, state);
                if exit == ControlExit::Diverges {
                    return (ControlExit::Diverges, TaskCarry::None);
                }
                let accessed = self.interner.resolve(*field).to_owned();
                let mut reported_siblings = fx_index_set();
                // Accessing one field of a record that contains OTHER must-use `Task` fields drops them!
                let base_head = expand_container_ty(self.tys, base.ty);
                if let TyKind::Record(row) = self.tys.get(base_head).clone() {
                    for (&other_name, &other_ty) in &row.fields {
                        if other_name != *field && contains_task(self.tys, other_ty) {
                            reported_siblings.insert(other_name);
                            let dropped = self.interner.resolve(other_name).to_owned();
                            self.emit(
                                Diagnostic::error(
                                    ErrorCode::E0430,
                                    format!(
                                        "accessing field `{accessed}` discards sibling must-use `Task` field `{dropped}`"
                                    ),
                                )
                                .with_primary_label(expr.span, "sibling `Task` field dropped here")
                                .with_note("destructure the record with `let { ... } = r;` so every `Task` field is consumed"),
                            );
                        }
                    }
                }
                // Also check dynamic carries (e.g. `{ f: () => t, x: 1 }.x`)!
                let field_carry = match base_carry {
                    TaskCarry::Record {
                        mut fields,
                        rest_opaque,
                    } => {
                        for (&other_name, other_carry) in &fields {
                            if other_name != *field
                                && !reported_siblings.contains(&other_name)
                                && other_carry.is_non_empty()
                            {
                                let dropped = self.interner.resolve(other_name).to_owned();
                                self.emit(
                                    Diagnostic::error(
                                        ErrorCode::E0430,
                                        format!(
                                            "accessing field `{accessed}` discards sibling must-use `Task` field `{dropped}`"
                                        ),
                                    )
                                    .with_primary_label(
                                        expr.span,
                                        "sibling `Task` field dropped here",
                                    )
                                    .with_note(
                                        "destructure the record with `let { ... } = r;` so every `Task` field is consumed",
                                    ),
                                );
                            }
                        }
                        if rest_opaque {
                            self.emit(
                                Diagnostic::error(
                                    ErrorCode::E0430,
                                    format!(
                                        "accessing field `{accessed}` discards sibling must-use `Task` value"
                                    ),
                                )
                                .with_primary_label(expr.span, "sibling `Task` dropped here")
                                .with_note(
                                    "destructure the record so every captured `Task` is consumed",
                                ),
                            );
                        }
                        fields.shift_remove(field).unwrap_or_default()
                    }
                    TaskCarry::Opaque => {
                        self.emit(
                            Diagnostic::error(
                                ErrorCode::E0430,
                                format!(
                                    "accessing field `{accessed}` discards must-use `Task` captured in record"
                                ),
                            )
                            .with_primary_label(expr.span, "captured `Task` dropped here"),
                        );
                        TaskCarry::None
                    }
                    _ => TaskCarry::None,
                };
                (ControlExit::Normal, field_carry)
            }
            TirExprKind::Call { callee, args, .. } => {
                let (c_exit, c_carry) = self.check_expr(callee, state);
                if c_exit == ControlExit::Diverges {
                    return (ControlExit::Diverges, TaskCarry::None);
                }
                for a in args {
                    let (a_exit, _) = self.check_expr(a, state);
                    if a_exit == ControlExit::Diverges {
                        return (ControlExit::Diverges, TaskCarry::None);
                    }
                }
                (ControlExit::Normal, c_carry.call_return())
            }
            TirExprKind::Block { stmts, tail } => {
                self.active_scopes.push(Vec::new());
                for stmt in stmts {
                    let exit = self.check_stmt(stmt, state);
                    if exit == ControlExit::Diverges {
                        let scope_locals = self.active_scopes.pop().unwrap_or_default();
                        for lid in scope_locals {
                            state.locals.shift_remove(&lid);
                        }
                        return (ControlExit::Diverges, TaskCarry::None);
                    }
                }
                let (exit, tail_carry) = if let Some(t) = tail {
                    self.check_expr(t, state)
                } else {
                    (ControlExit::Normal, TaskCarry::None)
                };
                let scope_locals = self.active_scopes.pop().unwrap_or_default();
                if exit == ControlExit::Normal {
                    self.report_unconsumed_in(state, &scope_locals);
                }
                for lid in scope_locals {
                    state.locals.shift_remove(&lid);
                }
                (exit, tail_carry)
            }
            TirExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let (c_exit, _) = self.check_expr(cond, state);
                if c_exit == ControlExit::Diverges {
                    return (ControlExit::Diverges, TaskCarry::None);
                }
                let mut then_state = state.clone();
                let (then_exit, then_carry) = self.check_expr(then_branch, &mut then_state);
                let mut else_state = state.clone();
                let (else_exit, else_carry) = if let Some(eb) = else_branch {
                    self.check_expr(eb, &mut else_state)
                } else {
                    (ControlExit::Normal, TaskCarry::None)
                };
                match (then_exit, else_exit) {
                    (ControlExit::Normal, ControlExit::Normal) => {
                        then_state.merge_from(&else_state);
                        *state = then_state;
                        (
                            ControlExit::Normal,
                            TaskCarry::merge(then_carry, else_carry),
                        )
                    }
                    (ControlExit::Normal, ControlExit::Diverges) => {
                        *state = then_state;
                        (ControlExit::Normal, then_carry)
                    }
                    (ControlExit::Diverges, ControlExit::Normal) => {
                        *state = else_state;
                        (ControlExit::Normal, else_carry)
                    }
                    (ControlExit::Diverges, ControlExit::Diverges) => {
                        (ControlExit::Diverges, TaskCarry::None)
                    }
                }
            }
            TirExprKind::Match {
                scrutinee,
                scrutinee_ty,
                arms,
            } => {
                let (s_exit, s_carry) = self.check_expr(scrutinee, state);
                if s_exit == ControlExit::Diverges {
                    return (ControlExit::Diverges, TaskCarry::None);
                }
                let base_state = state.clone();
                let mut merged: Option<FlowState> = None;
                let mut any_carry = TaskCarry::None;
                for arm in arms {
                    let mut arm_state = base_state.clone();
                    self.active_scopes.push(Vec::new());
                    self.bind_pat(&arm.pat, *scrutinee_ty, &s_carry, arm.span, &mut arm_state);
                    let mut exit = ControlExit::Normal;
                    let mut arm_carry = TaskCarry::None;
                    if let Some(g) = &arm.guard {
                        exit = self.check_expr(g, &mut arm_state).0;
                    }
                    if exit == ControlExit::Normal {
                        let (e, c) = self.check_expr(&arm.body, &mut arm_state);
                        exit = e;
                        arm_carry = c;
                    }
                    let arm_locals = self.active_scopes.pop().unwrap_or_default();
                    if exit == ControlExit::Normal {
                        self.report_unconsumed_in(&arm_state, &arm_locals);
                        for lid in arm_locals {
                            arm_state.locals.shift_remove(&lid);
                        }
                        any_carry = TaskCarry::merge(any_carry, arm_carry);
                        match &mut merged {
                            Some(m) => m.merge_from(&arm_state),
                            None => merged = Some(arm_state),
                        }
                    }
                }
                if let Some(m) = merged {
                    *state = m;
                    (ControlExit::Normal, any_carry)
                } else {
                    (ControlExit::Diverges, TaskCarry::None)
                }
            }
            TirExprKind::Try {
                body,
                scrutinee_ty,
                arms,
                ..
            } => {
                let pre_try_state = state.clone();
                let mut body_state = state.clone();
                let mut may_catch_any = false;
                let mut may_caught_tags = fx_index_set();
                let mut must_catch_any = false;
                let mut must_caught_tags = fx_index_set();
                for arm in arms {
                    collect_caught_tags(&arm.pat, &mut may_catch_any, &mut may_caught_tags);
                    if arm.guard.is_none() {
                        collect_caught_tags(&arm.pat, &mut must_catch_any, &mut must_caught_tags);
                    }
                }
                self.try_stack.push(TryContext {
                    scope_base: self.active_scopes.len(),
                    may_catch_any,
                    may_caught_tags,
                    must_catch_any,
                    must_caught_tags,
                    catch_entry_states: Vec::new(),
                });
                let (body_exit, body_carry) = self.check_expr(body, &mut body_state);
                let try_ctx = self.try_stack.pop();

                let mut catch_base_state = pre_try_state;
                if let Some(ctx) = &try_ctx {
                    for snap in &ctx.catch_entry_states {
                        catch_base_state.merge_from(snap);
                    }
                }

                let mut merged: Option<FlowState> = if body_exit == ControlExit::Normal {
                    Some(body_state)
                } else {
                    None
                };
                let mut any_carry = if body_exit == ControlExit::Normal {
                    body_carry
                } else {
                    TaskCarry::None
                };

                for arm in arms {
                    let mut arm_state = catch_base_state.clone();
                    self.active_scopes.push(Vec::new());
                    self.bind_pat(
                        &arm.pat,
                        *scrutinee_ty,
                        &TaskCarry::None,
                        arm.span,
                        &mut arm_state,
                    );
                    let mut exit = ControlExit::Normal;
                    let mut arm_carry = TaskCarry::None;
                    if let Some(g) = &arm.guard {
                        exit = self.check_expr(g, &mut arm_state).0;
                    }
                    if exit == ControlExit::Normal {
                        let (e, c) = self.check_expr(&arm.body, &mut arm_state);
                        exit = e;
                        arm_carry = c;
                    }
                    let arm_locals = self.active_scopes.pop().unwrap_or_default();
                    if exit == ControlExit::Normal {
                        self.report_unconsumed_in(&arm_state, &arm_locals);
                        for lid in arm_locals {
                            arm_state.locals.shift_remove(&lid);
                        }
                        any_carry = TaskCarry::merge(any_carry, arm_carry);
                        match &mut merged {
                            Some(m) => m.merge_from(&arm_state),
                            None => merged = Some(arm_state),
                        }
                    }
                }

                if let Some(m) = merged {
                    *state = m;
                    (ControlExit::Normal, any_carry)
                } else {
                    (ControlExit::Diverges, TaskCarry::None)
                }
            }
            TirExprKind::Provide { env, body, .. } => {
                let (e_exit, _) = self.check_expr(env, state);
                if e_exit == ControlExit::Diverges {
                    return (ControlExit::Diverges, TaskCarry::None);
                }
                self.check_expr(body, state)
            }
            TirExprKind::Closure { params, body, .. } => {
                // Collect outer unconsumed `Task` locals read or overwritten by this closure.
                let captured = self.collect_captured_locals(body, state);
                for &lid in captured.read_unconsumed.keys() {
                    state.mark_consumed(lid);
                }
                let captured_unconsumed = !captured.read_unconsumed.is_empty();

                // Check the closure's own body & parameters, seeded with all captured unconsumed
                // tasks so the closure itself MUST consume every captured task on all normal paths
                // and cannot overwrite an outer unconsumed `let mut` task without consuming it!
                let mut closure_state = FlowState::default();
                let mut root_ids = Vec::new();
                let mut closure_depths = fx_index_map();
                for &(lid, name, pty) in params {
                    closure_depths.insert(lid, 0);
                    self.local_names.insert(lid, name);
                    if contains_task(self.tys, pty) {
                        closure_state.locals.insert(
                            lid,
                            LocalTrack {
                                state: TaskState::Unconsumed,
                                span: body.span,
                                name: Some(name),
                                carry: TaskCarry::None,
                            },
                        );
                        root_ids.push(lid);
                    }
                }
                for (lid, track) in captured.read_unconsumed {
                    closure_depths.insert(lid, 0);
                    closure_state.locals.insert(lid, track);
                    if !root_ids.contains(&lid) {
                        root_ids.push(lid);
                    }
                }
                for (lid, track) in captured.assigned_unconsumed {
                    closure_depths.entry(lid).or_insert(0);
                    closure_state.locals.entry(lid).or_insert(track);
                }

                let saved_scopes = std::mem::take(&mut self.active_scopes);
                let saved_depths = std::mem::replace(&mut self.local_scope_depth, closure_depths);
                let saved_loops = std::mem::take(&mut self.loop_stack);
                let saved_tries = std::mem::take(&mut self.try_stack);
                let saved_ret_carry =
                    std::mem::replace(&mut self.current_return_carry, TaskCarry::None);
                self.active_scopes.push(root_ids);
                let (exit, body_carry) = self.check_expr(body, &mut closure_state);
                let checked_root_ids = self.active_scopes.pop().unwrap_or_default();
                let mut ret_carry =
                    std::mem::replace(&mut self.current_return_carry, saved_ret_carry);
                self.active_scopes = saved_scopes;
                self.local_scope_depth = saved_depths;
                self.loop_stack = saved_loops;
                self.try_stack = saved_tries;
                if exit == ControlExit::Normal {
                    self.report_unconsumed_in(&closure_state, &checked_root_ids);
                    ret_carry = TaskCarry::merge(ret_carry, body_carry);
                }
                let out_carry = if captured_unconsumed || ret_carry.is_non_empty() {
                    TaskCarry::Closure(Box::new(ret_carry))
                } else {
                    TaskCarry::None
                };
                (ControlExit::Normal, out_carry)
            }
        }
    }

    fn check_throw(&mut self, expr: &TirExpr, state: &mut FlowState) {
        let _ = self.check_expr(expr, state);
        if self.try_stack.is_empty() {
            return;
        }
        // Determine the set of tags this `throw` can produce (either a concrete `#Tag(...)`
        // expression or a closed variant type). `None` means unknown/open tag set.
        let mut remaining_tags: Option<FxIndexSet<Symbol>> = match &expr.kind {
            TirExprKind::Variant { tag, .. } => {
                let mut s = fx_index_set();
                s.insert(*tag);
                Some(s)
            }
            _ => {
                let exp = expand_container_ty(self.tys, expr.ty);
                match self.tys.get(exp).clone() {
                    TyKind::Variant(row)
                        if row.tail == RowTail::Closed && !row.cases.is_empty() =>
                    {
                        Some(row.cases.keys().copied().collect())
                    }
                    _ => None,
                }
            }
        };

        // Walk enclosing `try ... catch` handlers from innermost outward. For every handler that
        // MAY catch any still-uncaught tag:
        // 1. Report any unconsumed locals created inside that `try` body (`scope >= scope_base`).
        // 2. Snapshot outer-scope locals (e.g. an outer `let mut t = work()` assigned before
        //    `throw`) so the `catch` arms see the newly unconsumed obligation!
        // Stop walking outward only when all remaining tags are DEFINITELY caught (unguarded arm).
        for idx in (0..self.try_stack.len()).rev() {
            let (scope_base, may_match, must_catch_any, must_caught_tags) = {
                let ctx = &self.try_stack[idx];
                let may_match = match &remaining_tags {
                    Some(rem) => {
                        ctx.may_catch_any || rem.iter().any(|t| ctx.may_caught_tags.contains(t))
                    }
                    None => true,
                };
                (
                    ctx.scope_base,
                    may_match,
                    ctx.must_catch_any,
                    ctx.must_caught_tags.clone(),
                )
            };
            if may_match {
                let mut try_locals = Vec::new();
                for scope in self.active_scopes.iter().skip(scope_base) {
                    try_locals.extend(scope.iter().copied());
                }
                self.report_unconsumed_in(state, &try_locals);
                let mut outer_snapshot = state.clone();
                for lid in &try_locals {
                    outer_snapshot.locals.shift_remove(lid);
                }
                self.try_stack[idx].catch_entry_states.push(outer_snapshot);
            }
            if must_catch_any {
                break;
            }
            if let Some(rem) = &mut remaining_tags {
                for t in &must_caught_tags {
                    rem.shift_remove(t);
                }
                if rem.is_empty() {
                    break;
                }
            }
        }
    }

    fn check_stmt(&mut self, stmt: &TirStmt, state: &mut FlowState) -> ControlExit {
        match stmt {
            TirStmt::Let { pat, value, .. } => {
                let (exit, carry) = self.check_expr(value, state);
                if exit == ControlExit::Diverges {
                    return ControlExit::Diverges;
                }
                self.bind_pat(pat, value.ty, &carry, value.span, state);
                ControlExit::Normal
            }
            TirStmt::Assign { target, value } => {
                // Evaluate RHS first so `t = consume(t)` is valid
                let (exit, carry) = self.check_expr(value, state);
                if exit == ControlExit::Diverges {
                    return ControlExit::Diverges;
                }
                if let Some(track) = state.locals.get(target).cloned()
                    && track.state == TaskState::Unconsumed
                {
                    let name = track
                        .name
                        .or_else(|| self.local_names.get(target).copied())
                        .map_or("<task>", |sym| self.interner.resolve(sym))
                        .to_owned();
                    self.emit(
                        Diagnostic::error(
                            ErrorCode::E0430,
                            format!(
                                "must-use `Task` variable `{name}` overwritten without being consumed"
                            ),
                        )
                        .with_primary_label(value.span, "overwrites unconsumed `Task` here")
                        .with_secondary_label(track.span, "unconsumed `Task` bound here"),
                    );
                }
                let target_is_task = self
                    .module
                    .local_tys
                    .get(target)
                    .copied()
                    .is_some_and(|lty| contains_task(self.tys, lty));
                if target_is_task || carry.is_non_empty() {
                    let name = state
                        .locals
                        .get(target)
                        .and_then(|t| t.name)
                        .or_else(|| self.local_names.get(target).copied());
                    state.locals.insert(
                        *target,
                        LocalTrack {
                            state: TaskState::Unconsumed,
                            span: value.span,
                            name,
                            carry,
                        },
                    );
                    // Register `target` in its declaring scope (or scope 0 if captured from an
                    // outer scope) so block/function/loop exit checks it even when `target`'s
                    // static type didn't contain `Task` (e.g. `let mut f = dummy; f = () => t;`).
                    let depth = self.local_scope_depth.get(target).copied().unwrap_or(0);
                    let idx = if depth < self.active_scopes.len() {
                        depth
                    } else {
                        0
                    };
                    if let Some(scope) = self.active_scopes.get_mut(idx)
                        && !scope.contains(target)
                    {
                        scope.push(*target);
                    }
                }
                ControlExit::Normal
            }
            TirStmt::For { pat, iter, body } => {
                let (i_exit, i_carry) = self.check_expr(iter, state);
                if i_exit == ControlExit::Diverges {
                    return ControlExit::Diverges;
                }
                let elem_carry = if i_carry.is_non_empty() {
                    TaskCarry::Opaque
                } else {
                    TaskCarry::None
                };
                let iter_head = expand_container_ty(self.tys, iter.ty);
                let elem_ty = match self.tys.get(iter_head) {
                    TyKind::Array(elem) => *elem,
                    _ => self.tys.error,
                };
                let pre_loop = state.clone();

                // Pass 1 (silent): discover outer locals made unconsumed by iteration 1 or `continue`
                let prev_suppress = self.suppress_diagnostics;
                self.suppress_diagnostics = true;
                let (pass1_end, pass1_ctx) =
                    self.run_for_iteration(pat, elem_ty, &elem_carry, iter.span, body, &pre_loop);
                self.suppress_diagnostics = prev_suppress;

                let mut loop_entry = pre_loop.clone();
                if let Some(s) = pass1_end {
                    loop_entry.merge_from(&s);
                }
                for cs in &pass1_ctx.continue_states {
                    loop_entry.merge_from(cs);
                }

                // Pass 2 (emitting diagnostics): catches cross-iteration overwrites & all loop body leaks!
                let (pass2_end, pass2_ctx) =
                    self.run_for_iteration(pat, elem_ty, &elem_carry, iter.span, body, &loop_entry);

                // Post-loop state merges 0-iteration (`pre_loop`), normal loop completion, and all `break` paths
                let mut post = pre_loop;
                if let Some(s) = pass2_end {
                    post.merge_from(&s);
                }
                for bs in &pass2_ctx.break_states {
                    post.merge_from(bs);
                }
                *state = post;
                ControlExit::Normal
            }
            TirStmt::While { cond, body } => {
                let (c_exit, _) = self.check_expr(cond, state);
                if c_exit == ControlExit::Diverges {
                    return ControlExit::Diverges;
                }
                let pre_loop = state.clone();

                // Pass 1 (silent) -> compute conservative `loop_entry`
                let prev_suppress = self.suppress_diagnostics;
                self.suppress_diagnostics = true;
                let (pass1_end, pass1_ctx) = self.run_while_iteration(cond, body, &pre_loop);
                self.suppress_diagnostics = prev_suppress;

                let mut loop_entry = pre_loop.clone();
                if let Some(s) = pass1_end {
                    loop_entry.merge_from(&s);
                }
                for cs in &pass1_ctx.continue_states {
                    loop_entry.merge_from(cs);
                }

                // Pass 2 (emitting diagnostics)
                let (pass2_end, pass2_ctx) = self.run_while_iteration(cond, body, &loop_entry);

                let mut post = pre_loop;
                if let Some(s) = pass2_end {
                    post.merge_from(&s);
                }
                for bs in &pass2_ctx.break_states {
                    post.merge_from(bs);
                }
                *state = post;
                ControlExit::Normal
            }
            TirStmt::Detach { body } => {
                let captured = self.collect_captured_locals(body, state);
                for &lid in captured.read_unconsumed.keys() {
                    state.mark_consumed(lid);
                }
                // Mirror Closure checking: every captured unconsumed Task AND any outer `let mut`
                // assigned a Task inside `detach` must be consumed on all normal paths of `body`,
                // and `body`'s discarded tail result must not drop a Task!
                let mut detach_state = FlowState::default();
                let mut root_ids = Vec::new();
                let mut detach_depths = fx_index_map();
                for (lid, track) in captured.read_unconsumed {
                    detach_depths.insert(lid, 0);
                    detach_state.locals.insert(lid, track);
                    if !root_ids.contains(&lid) {
                        root_ids.push(lid);
                    }
                }
                for (lid, track) in captured.assigned_unconsumed {
                    detach_depths.entry(lid).or_insert(0);
                    detach_state.locals.entry(lid).or_insert(track);
                }
                let saved_scopes = std::mem::take(&mut self.active_scopes);
                let saved_depths = std::mem::replace(&mut self.local_scope_depth, detach_depths);
                let saved_loops = std::mem::take(&mut self.loop_stack);
                let saved_tries = std::mem::take(&mut self.try_stack);
                let saved_ret_carry =
                    std::mem::replace(&mut self.current_return_carry, TaskCarry::None);
                self.active_scopes.push(root_ids);
                let (exit, body_carry) = self.check_expr(body, &mut detach_state);
                let checked_root_ids = self.active_scopes.pop().unwrap_or_default();
                self.current_return_carry = saved_ret_carry;
                self.active_scopes = saved_scopes;
                self.local_scope_depth = saved_depths;
                self.loop_stack = saved_loops;
                self.try_stack = saved_tries;
                if exit == ControlExit::Normal {
                    self.report_unconsumed_in(&detach_state, &checked_root_ids);
                    if contains_task(self.tys, body.ty) || body_carry.is_non_empty() {
                        self.emit(
                            Diagnostic::error(
                                ErrorCode::E0430,
                                "must-use `Task` value discarded by `detach` block",
                            )
                            .with_primary_label(
                                body.span,
                                "`Task` returned by `detach` body is discarded",
                            )
                            .with_note("await the `Task` inside the `detach { ... };` block"),
                        );
                    }
                }
                ControlExit::Normal
            }
            TirStmt::Return(expr) => {
                if let Some(e) = expr {
                    let (e_exit, e_carry) = self.check_expr(e, state);
                    if e_exit == ControlExit::Diverges {
                        return ControlExit::Diverges;
                    }
                    let prev = std::mem::take(&mut self.current_return_carry);
                    self.current_return_carry = TaskCarry::merge(prev, e_carry);
                }
                // Normal early `return` must NOT silently abandon other unconsumed tasks!
                let all_ids: Vec<LocalId> = state.locals.keys().copied().collect();
                self.report_unconsumed_in(state, &all_ids);
                ControlExit::Diverges
            }
            TirStmt::Throw(expr) => {
                self.check_throw(expr, state);
                ControlExit::Diverges
            }
            TirStmt::Break | TirStmt::Continue => {
                // Check ALL locals bound inside the enclosing loop (across nested `if`/blocks AND `for` binder!)
                if let Some(lctx) = self.loop_stack.last() {
                    let base = lctx.scope_base;
                    let mut loop_locals = Vec::new();
                    for scope in self.active_scopes.iter().skip(base) {
                        loop_locals.extend(scope.iter().copied());
                    }
                    self.report_unconsumed_in(state, &loop_locals);
                    let mut outer_snapshot = state.clone();
                    for lid in &loop_locals {
                        outer_snapshot.locals.shift_remove(lid);
                    }
                    if let Some(lctx_mut) = self.loop_stack.last_mut() {
                        if matches!(stmt, TirStmt::Break) {
                            lctx_mut.break_states.push(outer_snapshot);
                        } else {
                            lctx_mut.continue_states.push(outer_snapshot);
                        }
                    }
                }
                ControlExit::Diverges
            }
            TirStmt::Expr(expr) => {
                let (exit, carry) = self.check_expr(expr, state);
                if exit == ControlExit::Normal
                    && (contains_task(self.tys, expr.ty) || carry.is_non_empty())
                {
                    self.emit(
                        Diagnostic::error(
                            ErrorCode::E0430,
                            "must-use `Task` value discarded by expression statement",
                        )
                        .with_primary_label(
                            expr.span,
                            "`Task` value must be awaited, returned, or passed to a function",
                        )
                        .with_note(
                            "for fire-and-forget background execution, use `detach { ... };`",
                        ),
                    );
                }
                exit
            }
        }
    }

    fn run_for_iteration(
        &mut self,
        pat: &TirPat,
        elem_ty: TyId,
        elem_carry: &TaskCarry,
        iter_span: Span,
        body: &TirExpr,
        entry: &FlowState,
    ) -> (Option<FlowState>, LoopContext) {
        let mut body_state = entry.clone();
        let scope_base = self.active_scopes.len();
        self.active_scopes.push(Vec::new());
        self.loop_stack.push(LoopContext {
            scope_base,
            break_states: Vec::new(),
            continue_states: Vec::new(),
        });
        self.bind_pat(pat, elem_ty, elem_carry, iter_span, &mut body_state);
        let (exit, _) = self.check_expr(body, &mut body_state);
        let iter_locals = self.active_scopes.pop().unwrap_or_default();
        let loop_ctx = self.loop_stack.pop().unwrap_or(LoopContext {
            scope_base,
            break_states: Vec::new(),
            continue_states: Vec::new(),
        });
        if exit == ControlExit::Normal {
            self.report_unconsumed_in(&body_state, &iter_locals);
            for lid in iter_locals {
                body_state.locals.shift_remove(&lid);
            }
            (Some(body_state), loop_ctx)
        } else {
            (None, loop_ctx)
        }
    }

    fn run_while_iteration(
        &mut self,
        cond: &TirExpr,
        body: &TirExpr,
        entry: &FlowState,
    ) -> (Option<FlowState>, LoopContext) {
        let mut body_state = entry.clone();
        let scope_base = self.active_scopes.len();
        self.loop_stack.push(LoopContext {
            scope_base,
            break_states: Vec::new(),
            continue_states: Vec::new(),
        });
        let (c_exit, _) = self.check_expr(cond, &mut body_state);
        let exit = if c_exit == ControlExit::Normal {
            self.check_expr(body, &mut body_state).0
        } else {
            ControlExit::Diverges
        };
        let loop_ctx = self.loop_stack.pop().unwrap_or(LoopContext {
            scope_base,
            break_states: Vec::new(),
            continue_states: Vec::new(),
        });
        if exit == ControlExit::Normal {
            (Some(body_state), loop_ctx)
        } else {
            (None, loop_ctx)
        }
    }

    fn bind_pat(
        &mut self,
        pat: &TirPat,
        ty: TyId,
        carry: &TaskCarry,
        span: Span,
        state: &mut FlowState,
    ) {
        let exp_ty = expand_container_ty(self.tys, ty);
        match pat {
            TirPat::Wildcard => {
                if carry.is_non_empty() || contains_task(self.tys, exp_ty) {
                    self.emit(
                        Diagnostic::error(
                            ErrorCode::E0430,
                            "must-use `Task` value cannot be discarded with `_`",
                        )
                        .with_primary_label(span, "`Task` discarded here")
                        .with_note(
                            "await the `Task`, pass it to a function, or use `detach { ... };`",
                        ),
                    );
                }
            }
            TirPat::Ident(lid, name) => {
                let depth = self.active_scopes.len().saturating_sub(1);
                self.local_scope_depth.insert(*lid, depth);
                self.local_names.insert(*lid, *name);
                let local_ty = self.module.local_tys.get(lid).copied().unwrap_or(exp_ty);
                if carry.is_non_empty() || contains_task(self.tys, local_ty) {
                    // Across `TirPat::Or` alternatives (`#A(p) | #B(p)`), the same `LocalId` is
                    // bound multiple times in the current scope — merge carries instead of
                    // overwriting an earlier alternative's obligation!
                    let already_in_scope = self
                        .active_scopes
                        .last()
                        .is_some_and(|scope| scope.contains(lid));
                    if already_in_scope && let Some(existing) = state.locals.get_mut(lid) {
                        existing.state = TaskState::Unconsumed;
                        existing.carry = TaskCarry::merge(existing.carry.clone(), carry.clone());
                    } else {
                        state.locals.insert(
                            *lid,
                            LocalTrack {
                                state: TaskState::Unconsumed,
                                span,
                                name: Some(*name),
                                carry: carry.clone(),
                            },
                        );
                    }
                    if let Some(scope) = self.active_scopes.last_mut()
                        && !scope.contains(lid)
                    {
                        scope.push(*lid);
                    }
                }
            }
            TirPat::Tuple(elems) => {
                let elem_tys = match self.tys.get(exp_ty).clone() {
                    TyKind::Tuple(ts) => ts,
                    _ => vec![self.tys.error; elems.len()],
                };
                for (idx, (sub, sub_ty)) in elems.iter().zip(elem_tys).enumerate() {
                    let sub_carry = carry.tuple_elem(idx);
                    self.bind_pat(sub, sub_ty, &sub_carry, span, state);
                }
            }
            TirPat::Record { fields, has_rest } => {
                let rec_fields = match self.tys.get(exp_ty).clone() {
                    TyKind::Record(row) => row.fields,
                    _ => fx_index_map(),
                };
                let mut bound = fx_index_set();
                for (fname, sub) in fields {
                    bound.insert(*fname);
                    let fty = rec_fields.get(fname).copied().unwrap_or(self.tys.error);
                    let sub_carry = carry.record_field(*fname);
                    self.bind_pat(sub, fty, &sub_carry, span, state);
                }
                if *has_rest {
                    let mut reported = fx_index_set();
                    for (&fname, &fty) in &rec_fields {
                        if !bound.contains(&fname) && contains_task(self.tys, fty) {
                            reported.insert(fname);
                            let label = self.interner.resolve(fname).to_owned();
                            self.emit(
                                Diagnostic::error(
                                    ErrorCode::E0430,
                                    format!(
                                        "must-use `Task` field `{label}` discarded by `..` record pattern"
                                    ),
                                )
                                .with_primary_label(span, "must-use `Task` field ignored here"),
                            );
                        }
                    }
                    match carry {
                        TaskCarry::Record {
                            fields: cfields,
                            rest_opaque,
                        } => {
                            for (&fname, fcarry) in cfields {
                                if !bound.contains(&fname)
                                    && !reported.contains(&fname)
                                    && fcarry.is_non_empty()
                                {
                                    let label = self.interner.resolve(fname).to_owned();
                                    self.emit(
                                        Diagnostic::error(
                                            ErrorCode::E0430,
                                            format!(
                                                "must-use `Task` field `{label}` discarded by `..` record pattern"
                                            ),
                                        )
                                        .with_primary_label(
                                            span,
                                            "must-use `Task` field ignored here",
                                        ),
                                    );
                                }
                            }
                            if *rest_opaque {
                                self.emit(
                                    Diagnostic::error(
                                        ErrorCode::E0430,
                                        "must-use `Task` field discarded by `..` record pattern",
                                    )
                                    .with_primary_label(span, "must-use `Task` field ignored here"),
                                );
                            }
                        }
                        TaskCarry::Opaque => {
                            self.emit(
                                Diagnostic::error(
                                    ErrorCode::E0430,
                                    "must-use `Task` field discarded by `..` record pattern",
                                )
                                .with_primary_label(span, "must-use `Task` field ignored here"),
                            );
                        }
                        _ => {}
                    }
                }
            }
            TirPat::Variant { tag, payload } => {
                if let Some(sub) = payload {
                    let pty = match self.tys.get(exp_ty).clone() {
                        TyKind::Variant(row) => row
                            .cases
                            .get(tag)
                            .copied()
                            .flatten()
                            .unwrap_or(self.tys.error),
                        _ => self.tys.error,
                    };
                    let sub_carry = carry.variant_payload(*tag);
                    self.bind_pat(sub, pty, &sub_carry, span, state);
                }
            }
            TirPat::Or(alts) => {
                for alt in alts {
                    self.bind_pat(alt, exp_ty, carry, span, state);
                }
            }
            TirPat::Literal(_) => {}
        }
    }

    fn report_unconsumed_in(&mut self, state: &FlowState, locals: &[LocalId]) {
        for lid in locals {
            if let Some(track) = state.locals.get(lid)
                && track.state == TaskState::Unconsumed
            {
                let name = track
                    .name
                    .or_else(|| self.local_names.get(lid).copied())
                    .map_or("<task>", |sym| self.interner.resolve(sym))
                    .to_owned();
                self.emit(
                    Diagnostic::error(
                        ErrorCode::E0430,
                        format!("must-use `Task` variable `{name}` is not consumed on all paths"),
                    )
                    .with_primary_label(track.span, "unconsumed `Task` created here")
                    .with_note("every `Task` must be awaited, returned, or passed to a function on all normal paths"),
                );
            }
        }
    }

    /// Collects outer `Unconsumed` `Task` locals referenced (read or assigned) inside `expr`.
    fn collect_captured_locals(&self, expr: &TirExpr, state: &FlowState) -> CapturedOuter {
        let mut out = CapturedOuter::default();
        self.collect_captured_expr(expr, state, &mut out);
        out
    }

    fn collect_captured_expr(&self, expr: &TirExpr, state: &FlowState, out: &mut CapturedOuter) {
        match &expr.kind {
            TirExprKind::Local(lid) => {
                if let Some(track) = state.locals.get(lid)
                    && track.state == TaskState::Unconsumed
                {
                    out.read_unconsumed
                        .entry(*lid)
                        .or_insert_with(|| track.clone());
                }
            }
            TirExprKind::Variant { payload, .. } => {
                if let Some(p) = payload {
                    self.collect_captured_expr(p, state, out);
                }
            }
            TirExprKind::Record { spread, fields } => {
                if let Some(s) = spread {
                    self.collect_captured_expr(s, state, out);
                }
                for (_, v) in fields {
                    self.collect_captured_expr(v, state, out);
                }
            }
            TirExprKind::Array(xs) | TirExprKind::Tuple(xs) => {
                for x in xs {
                    self.collect_captured_expr(x, state, out);
                }
            }
            TirExprKind::Unary { expr: inner, .. }
            | TirExprKind::Throw(inner)
            | TirExprKind::Await(inner)
            | TirExprKind::EffectAdapt { inner, .. } => {
                self.collect_captured_expr(inner, state, out);
            }
            TirExprKind::Binary { lhs, rhs, .. } => {
                self.collect_captured_expr(lhs, state, out);
                self.collect_captured_expr(rhs, state, out);
            }
            TirExprKind::Field { base, .. } => self.collect_captured_expr(base, state, out),
            TirExprKind::Call { callee, args, .. } => {
                self.collect_captured_expr(callee, state, out);
                for a in args {
                    self.collect_captured_expr(a, state, out);
                }
            }
            TirExprKind::Block { stmts, tail } => {
                for s in stmts {
                    self.collect_captured_stmt(s, state, out);
                }
                if let Some(t) = tail {
                    self.collect_captured_expr(t, state, out);
                }
            }
            TirExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.collect_captured_expr(cond, state, out);
                self.collect_captured_expr(then_branch, state, out);
                if let Some(e) = else_branch {
                    self.collect_captured_expr(e, state, out);
                }
            }
            TirExprKind::Match {
                scrutinee, arms, ..
            } => {
                self.collect_captured_expr(scrutinee, state, out);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        self.collect_captured_expr(g, state, out);
                    }
                    self.collect_captured_expr(&arm.body, state, out);
                }
            }
            TirExprKind::Try { body, arms, .. } => {
                self.collect_captured_expr(body, state, out);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        self.collect_captured_expr(g, state, out);
                    }
                    self.collect_captured_expr(&arm.body, state, out);
                }
            }
            TirExprKind::Provide { env, body, .. } => {
                self.collect_captured_expr(env, state, out);
                self.collect_captured_expr(body, state, out);
            }
            TirExprKind::Closure { body, .. } => self.collect_captured_expr(body, state, out),
            TirExprKind::Literal(_)
            | TirExprKind::DefRef(_)
            | TirExprKind::StdBuiltin(_)
            | TirExprKind::PerformAsk
            | TirExprKind::Error => {}
        }
    }

    fn collect_captured_stmt(&self, stmt: &TirStmt, state: &FlowState, out: &mut CapturedOuter) {
        match stmt {
            TirStmt::Assign { target, value } => {
                if let Some(track) = state.locals.get(target)
                    && track.state == TaskState::Unconsumed
                {
                    out.assigned_unconsumed
                        .entry(*target)
                        .or_insert_with(|| track.clone());
                }
                self.collect_captured_expr(value, state, out);
            }
            TirStmt::Let { value, .. }
            | TirStmt::Expr(value)
            | TirStmt::Throw(value)
            | TirStmt::Detach { body: value } => {
                self.collect_captured_expr(value, state, out);
            }
            TirStmt::For { iter, body, .. } => {
                self.collect_captured_expr(iter, state, out);
                self.collect_captured_expr(body, state, out);
            }
            TirStmt::While { cond, body } => {
                self.collect_captured_expr(cond, state, out);
                self.collect_captured_expr(body, state, out);
            }
            TirStmt::Return(e) => {
                if let Some(expr) = e {
                    self.collect_captured_expr(expr, state, out);
                }
            }
            TirStmt::Break | TirStmt::Continue => {}
        }
    }
}
