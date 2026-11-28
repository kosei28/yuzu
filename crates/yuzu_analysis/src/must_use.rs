//! Forward dataflow Must-Use static analysis for `Task<T, E>` (`E0430`).
//!
//! Ensures every `Task` value (or composite value containing a `Task`, or closure capturing
//! an unconsumed `Task`) is consumed on every normal control-flow path (via `await`, `return`,
//! function argument, or transfer), while allowing exception (`throw` / failing `await`) edges
//! to rely on the runtime `$yuzuSpawn` unhandled-rejection guard (spec §5.2, ADR-0005).

use yuzu_base::{FxIndexMap, FxIndexSet, Interner, Span, Symbol, fx_index_map, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_ty::{
    CanonTy, LocalId, ResolvedBinOp, TirExpr, TirExprKind, TirItem, TirModule, TirPat, TirProject,
    TirStmt, TyId, TyInterner, TyKind,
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
        loop_stack: Vec::new(),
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

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum TaskState {
    Unconsumed,
    Consumed,
}

#[derive(Copy, Clone, Debug)]
struct LocalTrack {
    state: TaskState,
    span: Span,
    name: Option<Symbol>,
}

#[derive(Clone, Debug, Default)]
struct FlowState {
    locals: FxIndexMap<LocalId, LocalTrack>,
}

impl FlowState {
    fn mark_consumed(&mut self, lid: LocalId) {
        if let Some(track) = self.locals.get_mut(&lid) {
            track.state = TaskState::Consumed;
        }
    }

    fn merge_from(&mut self, other: &Self) {
        for (&lid, track) in &mut self.locals {
            if let Some(other_track) = other.locals.get(&lid)
                && (track.state == TaskState::Unconsumed
                    || other_track.state == TaskState::Unconsumed)
            {
                track.state = TaskState::Unconsumed;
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

struct MustUseChecker<'a> {
    module: &'a TirModule,
    tys: &'a mut TyInterner,
    interner: &'a Interner,
    diagnostics: &'a mut Vec<Diagnostic>,
    active_scopes: Vec<Vec<LocalId>>,
    loop_stack: Vec<LoopContext>,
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
                    let _ = self.check_expr(&c.value, &mut state);
                }
                TirItem::Fn(f) => {
                    let mut state = FlowState::default();
                    let mut param_ids = Vec::new();
                    for &(lid, name, pty) in &f.params {
                        if contains_task(self.tys, pty) {
                            state.locals.insert(
                                lid,
                                LocalTrack {
                                    state: TaskState::Unconsumed,
                                    span: f.body.span,
                                    name: Some(name),
                                },
                            );
                            param_ids.push(lid);
                        }
                    }
                    self.active_scopes.push(param_ids.clone());
                    let (exit, _) = self.check_expr(&f.body, &mut state);
                    self.active_scopes.pop();
                    if exit == ControlExit::Normal {
                        self.report_unconsumed_in(&state, &param_ids);
                    }
                }
                TirItem::ExternBlock(_) => {}
            }
        }
    }

    /// Returns `(control_exit, carries_must_use)` where `carries_must_use` is `true` if the
    /// expression's result type contains a `Task` OR is a closure that captured an unconsumed `Task`.
    fn check_expr(&mut self, expr: &TirExpr, state: &mut FlowState) -> (ControlExit, bool) {
        let ty_is_task = contains_task(self.tys, expr.ty);
        match &expr.kind {
            TirExprKind::Local(lid) => {
                let was_tracked = state.locals.contains_key(lid);
                state.mark_consumed(*lid);
                (ControlExit::Normal, ty_is_task || was_tracked)
            }
            TirExprKind::Literal(_)
            | TirExprKind::DefRef(_)
            | TirExprKind::StdBuiltin(_)
            | TirExprKind::PerformAsk
            | TirExprKind::Error => (ControlExit::Normal, ty_is_task),
            TirExprKind::Variant { payload, .. } => {
                if let Some(p) = payload {
                    let (exit, carries) = self.check_expr(p, state);
                    (exit, ty_is_task || carries)
                } else {
                    (ControlExit::Normal, ty_is_task)
                }
            }
            TirExprKind::Record { spread, fields } => {
                let mut carries = ty_is_task;
                if let Some(sp) = spread {
                    let (exit, sp_carries) = self.check_expr(sp, state);
                    carries |= sp_carries;
                    if exit == ControlExit::Diverges {
                        return (ControlExit::Diverges, false);
                    }
                    // Reject overwriting a must-use `Task` field from the spread record without consuming it
                    let sp_head = expand_container_ty(self.tys, sp.ty);
                    if let TyKind::Record(row) = self.tys.get(sp_head).clone() {
                        for (fname, val) in fields {
                            if let Some(&prev_ty) = row.fields.get(fname)
                                && contains_task(self.tys, prev_ty)
                            {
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
                }
                for (_, v) in fields {
                    let (exit, v_carries) = self.check_expr(v, state);
                    carries |= v_carries;
                    if exit == ControlExit::Diverges {
                        return (ControlExit::Diverges, false);
                    }
                }
                (ControlExit::Normal, carries)
            }
            TirExprKind::Array(xs) | TirExprKind::Tuple(xs) => {
                let mut carries = ty_is_task;
                for x in xs {
                    let (exit, x_carries) = self.check_expr(x, state);
                    carries |= x_carries;
                    if exit == ControlExit::Diverges {
                        return (ControlExit::Diverges, false);
                    }
                }
                (ControlExit::Normal, carries)
            }
            TirExprKind::Unary { expr: inner, .. }
            | TirExprKind::Await(inner)
            | TirExprKind::EffectAdapt { inner, .. } => {
                let (exit, inner_carries) = self.check_expr(inner, state);
                let out_carries = if matches!(expr.kind, TirExprKind::Await(_)) {
                    ty_is_task
                } else {
                    ty_is_task || inner_carries
                };
                (exit, out_carries)
            }
            TirExprKind::Throw(inner) => {
                let _ = self.check_expr(inner, state);
                // Exception edge: `$yuzuSpawn` guards any still-running tasks at runtime!
                (ControlExit::Diverges, false)
            }
            TirExprKind::Binary { op, lhs, rhs } => {
                let (l_exit, _) = self.check_expr(lhs, state);
                if l_exit == ControlExit::Diverges {
                    return (ControlExit::Diverges, false);
                }
                if matches!(op, ResolvedBinOp::BoolAnd | ResolvedBinOp::BoolOr) {
                    // Short-circuit: `rhs` may be skipped, so merge conservatively!
                    let mut rhs_state = state.clone();
                    let _ = self.check_expr(rhs, &mut rhs_state);
                    state.merge_from(&rhs_state);
                    return (ControlExit::Normal, ty_is_task);
                }
                let (r_exit, _) = self.check_expr(rhs, state);
                (r_exit, ty_is_task)
            }
            TirExprKind::Field { base, field } => {
                let (exit, _) = self.check_expr(base, state);
                if exit == ControlExit::Diverges {
                    return (ControlExit::Diverges, false);
                }
                // Accessing one field of a record that contains OTHER must-use `Task` fields drops them!
                let base_head = expand_container_ty(self.tys, base.ty);
                if let TyKind::Record(row) = self.tys.get(base_head).clone() {
                    for (&other_name, &other_ty) in &row.fields {
                        if other_name != *field && contains_task(self.tys, other_ty) {
                            let accessed = self.interner.resolve(*field).to_owned();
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
                (ControlExit::Normal, ty_is_task)
            }
            TirExprKind::Call { callee, args, .. } => {
                let (c_exit, _) = self.check_expr(callee, state);
                if c_exit == ControlExit::Diverges {
                    return (ControlExit::Diverges, false);
                }
                for a in args {
                    let (a_exit, _) = self.check_expr(a, state);
                    if a_exit == ControlExit::Diverges {
                        return (ControlExit::Diverges, false);
                    }
                }
                (ControlExit::Normal, ty_is_task)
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
                        return (ControlExit::Diverges, false);
                    }
                }
                let (exit, tail_carries) = if let Some(t) = tail {
                    self.check_expr(t, state)
                } else {
                    (ControlExit::Normal, false)
                };
                let scope_locals = self.active_scopes.pop().unwrap_or_default();
                if exit == ControlExit::Normal {
                    self.report_unconsumed_in(state, &scope_locals);
                }
                for lid in scope_locals {
                    state.locals.shift_remove(&lid);
                }
                (exit, ty_is_task || tail_carries)
            }
            TirExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let (c_exit, _) = self.check_expr(cond, state);
                if c_exit == ControlExit::Diverges {
                    return (ControlExit::Diverges, false);
                }
                let mut then_state = state.clone();
                let (then_exit, then_carries) = self.check_expr(then_branch, &mut then_state);
                let mut else_state = state.clone();
                let (else_exit, else_carries) = if let Some(eb) = else_branch {
                    self.check_expr(eb, &mut else_state)
                } else {
                    (ControlExit::Normal, false)
                };
                match (then_exit, else_exit) {
                    (ControlExit::Normal, ControlExit::Normal) => {
                        then_state.merge_from(&else_state);
                        *state = then_state;
                        (
                            ControlExit::Normal,
                            ty_is_task || then_carries || else_carries,
                        )
                    }
                    (ControlExit::Normal, ControlExit::Diverges) => {
                        *state = then_state;
                        (ControlExit::Normal, ty_is_task || then_carries)
                    }
                    (ControlExit::Diverges, ControlExit::Normal) => {
                        *state = else_state;
                        (ControlExit::Normal, ty_is_task || else_carries)
                    }
                    (ControlExit::Diverges, ControlExit::Diverges) => {
                        (ControlExit::Diverges, false)
                    }
                }
            }
            TirExprKind::Match {
                scrutinee,
                scrutinee_ty,
                arms,
            } => {
                let (s_exit, _) = self.check_expr(scrutinee, state);
                if s_exit == ControlExit::Diverges {
                    return (ControlExit::Diverges, false);
                }
                let base_state = state.clone();
                let mut merged: Option<FlowState> = None;
                let mut any_carries = ty_is_task;
                for arm in arms {
                    let mut arm_state = base_state.clone();
                    self.active_scopes.push(Vec::new());
                    self.bind_pat(&arm.pat, *scrutinee_ty, false, arm.span, &mut arm_state);
                    let mut exit = ControlExit::Normal;
                    let mut arm_carries = false;
                    if let Some(g) = &arm.guard {
                        exit = self.check_expr(g, &mut arm_state).0;
                    }
                    if exit == ControlExit::Normal {
                        let (e, c) = self.check_expr(&arm.body, &mut arm_state);
                        exit = e;
                        arm_carries = c;
                    }
                    let arm_locals = self.active_scopes.pop().unwrap_or_default();
                    if exit == ControlExit::Normal {
                        self.report_unconsumed_in(&arm_state, &arm_locals);
                        for lid in arm_locals {
                            arm_state.locals.shift_remove(&lid);
                        }
                        any_carries |= arm_carries;
                        match &mut merged {
                            Some(m) => m.merge_from(&arm_state),
                            None => merged = Some(arm_state),
                        }
                    }
                }
                if let Some(m) = merged {
                    *state = m;
                    (ControlExit::Normal, any_carries)
                } else {
                    (ControlExit::Diverges, false)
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
                let (body_exit, body_carries) = self.check_expr(body, &mut body_state);

                let mut merged: Option<FlowState> = if body_exit == ControlExit::Normal {
                    Some(body_state)
                } else {
                    None
                };
                let mut any_carries =
                    ty_is_task || (body_exit == ControlExit::Normal && body_carries);

                for arm in arms {
                    let mut arm_state = pre_try_state.clone();
                    self.active_scopes.push(Vec::new());
                    self.bind_pat(&arm.pat, *scrutinee_ty, false, arm.span, &mut arm_state);
                    let mut exit = ControlExit::Normal;
                    let mut arm_carries = false;
                    if let Some(g) = &arm.guard {
                        exit = self.check_expr(g, &mut arm_state).0;
                    }
                    if exit == ControlExit::Normal {
                        let (e, c) = self.check_expr(&arm.body, &mut arm_state);
                        exit = e;
                        arm_carries = c;
                    }
                    let arm_locals = self.active_scopes.pop().unwrap_or_default();
                    if exit == ControlExit::Normal {
                        self.report_unconsumed_in(&arm_state, &arm_locals);
                        for lid in arm_locals {
                            arm_state.locals.shift_remove(&lid);
                        }
                        any_carries |= arm_carries;
                        match &mut merged {
                            Some(m) => m.merge_from(&arm_state),
                            None => merged = Some(arm_state),
                        }
                    }
                }

                if let Some(m) = merged {
                    *state = m;
                    (ControlExit::Normal, any_carries)
                } else {
                    (ControlExit::Diverges, false)
                }
            }
            TirExprKind::Provide { env, body, .. } => {
                let (e_exit, _) = self.check_expr(env, state);
                if e_exit == ControlExit::Diverges {
                    return (ControlExit::Diverges, false);
                }
                self.check_expr(body, state)
            }
            TirExprKind::Closure { params, body, .. } => {
                // Transfer any captured outer unconsumed `Task` obligation onto the closure value itself!
                let captured_unconsumed = self.mark_captured_locals(body, state);
                // Independently check the closure's own body & parameters
                let mut closure_state = FlowState::default();
                let mut param_ids = Vec::new();
                for &(lid, name, pty) in params {
                    if contains_task(self.tys, pty) {
                        closure_state.locals.insert(
                            lid,
                            LocalTrack {
                                state: TaskState::Unconsumed,
                                span: body.span,
                                name: Some(name),
                            },
                        );
                        param_ids.push(lid);
                    }
                }
                let saved_scopes = std::mem::take(&mut self.active_scopes);
                let saved_loops = std::mem::take(&mut self.loop_stack);
                self.active_scopes.push(param_ids.clone());
                let (exit, _) = self.check_expr(body, &mut closure_state);
                self.active_scopes = saved_scopes;
                self.loop_stack = saved_loops;
                if exit == ControlExit::Normal {
                    self.report_unconsumed_in(&closure_state, &param_ids);
                }
                (ControlExit::Normal, ty_is_task || captured_unconsumed)
            }
        }
    }

    fn check_stmt(&mut self, stmt: &TirStmt, state: &mut FlowState) -> ControlExit {
        match stmt {
            TirStmt::Let { pat, value, .. } => {
                let (exit, carries) = self.check_expr(value, state);
                if exit == ControlExit::Diverges {
                    return ControlExit::Diverges;
                }
                self.bind_pat(pat, value.ty, carries, value.span, state);
                ControlExit::Normal
            }
            TirStmt::Assign { target, value } => {
                // Evaluate RHS first so `t = consume(t)` is valid
                let (exit, carries) = self.check_expr(value, state);
                if exit == ControlExit::Diverges {
                    return ControlExit::Diverges;
                }
                if let Some(&track) = state.locals.get(target)
                    && track.state == TaskState::Unconsumed
                {
                    let name = track
                        .name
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
                if target_is_task || carries {
                    let name = state.locals.get(target).and_then(|t| t.name);
                    state.locals.insert(
                        *target,
                        LocalTrack {
                            state: TaskState::Unconsumed,
                            span: value.span,
                            name,
                        },
                    );
                }
                ControlExit::Normal
            }
            TirStmt::For { pat, iter, body } => {
                let (i_exit, _) = self.check_expr(iter, state);
                if i_exit == ControlExit::Diverges {
                    return ControlExit::Diverges;
                }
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
                    self.run_for_iteration(pat, elem_ty, iter.span, body, &pre_loop);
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
                    self.run_for_iteration(pat, elem_ty, iter.span, body, &loop_entry);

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
                let _ = self.mark_captured_locals(body, state);
                let mut detach_state = FlowState::default();
                let saved_scopes = std::mem::take(&mut self.active_scopes);
                let saved_loops = std::mem::take(&mut self.loop_stack);
                let _ = self.check_expr(body, &mut detach_state);
                self.active_scopes = saved_scopes;
                self.loop_stack = saved_loops;
                ControlExit::Normal
            }
            TirStmt::Return(expr) => {
                if let Some(e) = expr
                    && self.check_expr(e, state).0 == ControlExit::Diverges
                {
                    return ControlExit::Diverges;
                }
                // Normal early `return` must NOT silently abandon other unconsumed tasks!
                let all_ids: Vec<LocalId> = state.locals.keys().copied().collect();
                self.report_unconsumed_in(state, &all_ids);
                ControlExit::Diverges
            }
            TirStmt::Throw(expr) => {
                let _ = self.check_expr(expr, state);
                // Exception edge: `$yuzuSpawn` handles other running tasks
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
                let (exit, carries) = self.check_expr(expr, state);
                if exit == ControlExit::Normal && carries {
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
        self.bind_pat(pat, elem_ty, false, iter_span, &mut body_state);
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
        carries_task: bool,
        span: Span,
        state: &mut FlowState,
    ) {
        let exp_ty = expand_container_ty(self.tys, ty);
        match pat {
            TirPat::Wildcard => {
                if carries_task || contains_task(self.tys, exp_ty) {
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
                let local_ty = self.module.local_tys.get(lid).copied().unwrap_or(exp_ty);
                if carries_task || contains_task(self.tys, local_ty) {
                    state.locals.insert(
                        *lid,
                        LocalTrack {
                            state: TaskState::Unconsumed,
                            span,
                            name: Some(*name),
                        },
                    );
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
                for (sub, sub_ty) in elems.iter().zip(elem_tys) {
                    self.bind_pat(sub, sub_ty, false, span, state);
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
                    self.bind_pat(sub, fty, false, span, state);
                }
                if *has_rest {
                    for (&fname, &fty) in &rec_fields {
                        if !bound.contains(&fname) && contains_task(self.tys, fty) {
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
                    self.bind_pat(sub, pty, false, span, state);
                }
            }
            TirPat::Or(alts) => {
                for alt in alts {
                    self.bind_pat(alt, exp_ty, carries_task, span, state);
                }
            }
            TirPat::Literal(_) => {}
        }
    }

    fn report_unconsumed_in(&mut self, state: &FlowState, locals: &[LocalId]) {
        for lid in locals {
            if let Some(&track) = state.locals.get(lid)
                && track.state == TaskState::Unconsumed
            {
                let name = track
                    .name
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

    /// Marks captured outer `Task` locals as consumed and returns `true` if any captured local
    /// was still `Unconsumed` (so the enclosing closure carries the Must-Use obligation!).
    fn mark_captured_locals(&self, expr: &TirExpr, state: &mut FlowState) -> bool {
        match &expr.kind {
            TirExprKind::Local(lid) => {
                let was_unconsumed = state
                    .locals
                    .get(lid)
                    .is_some_and(|t| t.state == TaskState::Unconsumed);
                state.mark_consumed(*lid);
                was_unconsumed
            }
            TirExprKind::Variant { payload, .. } => payload
                .as_deref()
                .is_some_and(|p| self.mark_captured_locals(p, state)),
            TirExprKind::Record { spread, fields } => {
                let mut captured = spread
                    .as_deref()
                    .is_some_and(|s| self.mark_captured_locals(s, state));
                for (_, v) in fields {
                    captured |= self.mark_captured_locals(v, state);
                }
                captured
            }
            TirExprKind::Array(xs) | TirExprKind::Tuple(xs) => {
                let mut captured = false;
                for x in xs {
                    captured |= self.mark_captured_locals(x, state);
                }
                captured
            }
            TirExprKind::Unary { expr: inner, .. }
            | TirExprKind::Throw(inner)
            | TirExprKind::Await(inner)
            | TirExprKind::EffectAdapt { inner, .. } => self.mark_captured_locals(inner, state),
            TirExprKind::Binary { lhs, rhs, .. } => {
                let l = self.mark_captured_locals(lhs, state);
                let r = self.mark_captured_locals(rhs, state);
                l || r
            }
            TirExprKind::Field { base, .. } => self.mark_captured_locals(base, state),
            TirExprKind::Call { callee, args, .. } => {
                let mut captured = self.mark_captured_locals(callee, state);
                for a in args {
                    captured |= self.mark_captured_locals(a, state);
                }
                captured
            }
            TirExprKind::Block { stmts, tail } => {
                let mut captured = false;
                for s in stmts {
                    captured |= self.mark_captured_stmt(s, state);
                }
                if let Some(t) = tail {
                    captured |= self.mark_captured_locals(t, state);
                }
                captured
            }
            TirExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let mut captured = self.mark_captured_locals(cond, state);
                captured |= self.mark_captured_locals(then_branch, state);
                if let Some(e) = else_branch {
                    captured |= self.mark_captured_locals(e, state);
                }
                captured
            }
            TirExprKind::Match {
                scrutinee, arms, ..
            } => {
                let mut captured = self.mark_captured_locals(scrutinee, state);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        captured |= self.mark_captured_locals(g, state);
                    }
                    captured |= self.mark_captured_locals(&arm.body, state);
                }
                captured
            }
            TirExprKind::Try { body, arms, .. } => {
                let mut captured = self.mark_captured_locals(body, state);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        captured |= self.mark_captured_locals(g, state);
                    }
                    captured |= self.mark_captured_locals(&arm.body, state);
                }
                captured
            }
            TirExprKind::Provide { env, body, .. } => {
                let e = self.mark_captured_locals(env, state);
                let b = self.mark_captured_locals(body, state);
                e || b
            }
            TirExprKind::Closure { body, .. } => self.mark_captured_locals(body, state),
            TirExprKind::Literal(_)
            | TirExprKind::DefRef(_)
            | TirExprKind::StdBuiltin(_)
            | TirExprKind::PerformAsk
            | TirExprKind::Error => false,
        }
    }

    fn mark_captured_stmt(&self, stmt: &TirStmt, state: &mut FlowState) -> bool {
        match stmt {
            TirStmt::Let { value, .. }
            | TirStmt::Assign { value, .. }
            | TirStmt::Expr(value)
            | TirStmt::Throw(value)
            | TirStmt::Detach { body: value } => self.mark_captured_locals(value, state),
            TirStmt::For { iter, body, .. } => {
                let i = self.mark_captured_locals(iter, state);
                let b = self.mark_captured_locals(body, state);
                i || b
            }
            TirStmt::While { cond, body } => {
                let c = self.mark_captured_locals(cond, state);
                let b = self.mark_captured_locals(body, state);
                c || b
            }
            TirStmt::Return(e) => e
                .as_ref()
                .is_some_and(|expr| self.mark_captured_locals(expr, state)),
            TirStmt::Break | TirStmt::Continue => false,
        }
    }
}
