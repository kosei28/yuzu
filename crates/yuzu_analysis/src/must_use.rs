//! Forward dataflow Must-Use static analysis for `Task<T, E>` (`E0430`).
//!
//! Ensures every `Task` value (or composite value containing a `Task`) is consumed on every
//! normal control-flow path (via `await`, `return`, function argument, or transfer), while
//! allowing exception (`throw` / failing `await`) edges to rely on the runtime `$yuzuSpawn`
//! unhandled-rejection guard (spec §5.2, ADR-0005).

use yuzu_base::{FxIndexMap, FxIndexSet, Interner, Span, Symbol, fx_index_map, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_ty::{
    CanonTy, LocalId, TirExpr, TirExprKind, TirItem, TirModule, TirPat, TirProject, TirStmt, TyId,
    TyInterner, TyKind,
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
    };
    checker.walk_items(&module.items);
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

struct MustUseChecker<'a> {
    module: &'a TirModule,
    tys: &'a mut TyInterner,
    interner: &'a Interner,
    diagnostics: &'a mut Vec<Diagnostic>,
}

impl MustUseChecker<'_> {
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
                    let exit = self.check_expr(&f.body, &mut state);
                    if exit == ControlExit::Normal {
                        self.report_unconsumed_in(&state, &param_ids);
                    }
                }
                TirItem::ExternBlock(_) => {}
            }
        }
    }

    fn check_expr(&mut self, expr: &TirExpr, state: &mut FlowState) -> ControlExit {
        match &expr.kind {
            TirExprKind::Local(lid) => {
                state.mark_consumed(*lid);
                ControlExit::Normal
            }
            TirExprKind::Literal(_)
            | TirExprKind::DefRef(_)
            | TirExprKind::StdBuiltin(_)
            | TirExprKind::PerformAsk
            | TirExprKind::Error => ControlExit::Normal,
            TirExprKind::Variant { payload, .. } => {
                if let Some(p) = payload {
                    self.check_expr(p, state)
                } else {
                    ControlExit::Normal
                }
            }
            TirExprKind::Record { spread, fields } => {
                if let Some(s) = spread
                    && self.check_expr(s, state) == ControlExit::Diverges
                {
                    return ControlExit::Diverges;
                }
                for (_, v) in fields {
                    if self.check_expr(v, state) == ControlExit::Diverges {
                        return ControlExit::Diverges;
                    }
                }
                ControlExit::Normal
            }
            TirExprKind::Array(xs) | TirExprKind::Tuple(xs) => {
                for x in xs {
                    if self.check_expr(x, state) == ControlExit::Diverges {
                        return ControlExit::Diverges;
                    }
                }
                ControlExit::Normal
            }
            TirExprKind::Unary { expr: inner, .. }
            | TirExprKind::Await(inner)
            | TirExprKind::EffectAdapt { inner, .. } => self.check_expr(inner, state),
            TirExprKind::Throw(inner) => {
                let _ = self.check_expr(inner, state);
                // Exception edge: `$yuzuSpawn` guards any still-running tasks at runtime!
                ControlExit::Diverges
            }
            TirExprKind::Binary { lhs, rhs, .. } => {
                if self.check_expr(lhs, state) == ControlExit::Diverges {
                    return ControlExit::Diverges;
                }
                self.check_expr(rhs, state)
            }
            TirExprKind::Field { base, .. } => self.check_expr(base, state),
            TirExprKind::Call { callee, args, .. } => {
                if self.check_expr(callee, state) == ControlExit::Diverges {
                    return ControlExit::Diverges;
                }
                for a in args {
                    if self.check_expr(a, state) == ControlExit::Diverges {
                        return ControlExit::Diverges;
                    }
                }
                ControlExit::Normal
            }
            TirExprKind::Block { stmts, tail } => {
                let mut scope_locals = Vec::new();
                for stmt in stmts {
                    let exit = self.check_stmt(stmt, state, &mut scope_locals);
                    if exit == ControlExit::Diverges {
                        // Clean up block-local entries from state before returning
                        for lid in scope_locals {
                            state.locals.shift_remove(&lid);
                        }
                        return ControlExit::Diverges;
                    }
                }
                let exit = if let Some(t) = tail {
                    self.check_expr(t, state)
                } else {
                    ControlExit::Normal
                };
                if exit == ControlExit::Normal {
                    self.report_unconsumed_in(state, &scope_locals);
                }
                for lid in scope_locals {
                    state.locals.shift_remove(&lid);
                }
                exit
            }
            TirExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if self.check_expr(cond, state) == ControlExit::Diverges {
                    return ControlExit::Diverges;
                }
                let mut then_state = state.clone();
                let then_exit = self.check_expr(then_branch, &mut then_state);
                let mut else_state = state.clone();
                let else_exit = if let Some(eb) = else_branch {
                    self.check_expr(eb, &mut else_state)
                } else {
                    ControlExit::Normal
                };
                match (then_exit, else_exit) {
                    (ControlExit::Normal, ControlExit::Normal) => {
                        then_state.merge_from(&else_state);
                        *state = then_state;
                        ControlExit::Normal
                    }
                    (ControlExit::Normal, ControlExit::Diverges) => {
                        *state = then_state;
                        ControlExit::Normal
                    }
                    (ControlExit::Diverges, ControlExit::Normal) => {
                        *state = else_state;
                        ControlExit::Normal
                    }
                    (ControlExit::Diverges, ControlExit::Diverges) => ControlExit::Diverges,
                }
            }
            TirExprKind::Match {
                scrutinee,
                scrutinee_ty,
                arms,
            } => {
                if self.check_expr(scrutinee, state) == ControlExit::Diverges {
                    return ControlExit::Diverges;
                }
                let base_state = state.clone();
                let mut merged: Option<FlowState> = None;
                for arm in arms {
                    let mut arm_state = base_state.clone();
                    let mut arm_locals = Vec::new();
                    self.bind_pat(
                        &arm.pat,
                        *scrutinee_ty,
                        arm.span,
                        &mut arm_state,
                        &mut arm_locals,
                    );
                    let mut exit = ControlExit::Normal;
                    if let Some(g) = &arm.guard {
                        exit = self.check_expr(g, &mut arm_state);
                    }
                    if exit == ControlExit::Normal {
                        exit = self.check_expr(&arm.body, &mut arm_state);
                    }
                    if exit == ControlExit::Normal {
                        self.report_unconsumed_in(&arm_state, &arm_locals);
                        for lid in arm_locals {
                            arm_state.locals.shift_remove(&lid);
                        }
                        match &mut merged {
                            Some(m) => m.merge_from(&arm_state),
                            None => merged = Some(arm_state),
                        }
                    }
                }
                if let Some(m) = merged {
                    *state = m;
                    ControlExit::Normal
                } else {
                    ControlExit::Diverges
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
                let body_exit = self.check_expr(body, &mut body_state);

                let mut merged: Option<FlowState> = if body_exit == ControlExit::Normal {
                    Some(body_state)
                } else {
                    None
                };

                // Catch arms execute if `body` threw; outer pre-try tasks remain tracked across catch
                for arm in arms {
                    let mut arm_state = pre_try_state.clone();
                    let mut arm_locals = Vec::new();
                    self.bind_pat(
                        &arm.pat,
                        *scrutinee_ty,
                        arm.span,
                        &mut arm_state,
                        &mut arm_locals,
                    );
                    let mut exit = ControlExit::Normal;
                    if let Some(g) = &arm.guard {
                        exit = self.check_expr(g, &mut arm_state);
                    }
                    if exit == ControlExit::Normal {
                        exit = self.check_expr(&arm.body, &mut arm_state);
                    }
                    if exit == ControlExit::Normal {
                        self.report_unconsumed_in(&arm_state, &arm_locals);
                        for lid in arm_locals {
                            arm_state.locals.shift_remove(&lid);
                        }
                        match &mut merged {
                            Some(m) => m.merge_from(&arm_state),
                            None => merged = Some(arm_state),
                        }
                    }
                }

                if let Some(m) = merged {
                    *state = m;
                    ControlExit::Normal
                } else {
                    ControlExit::Diverges
                }
            }
            TirExprKind::Provide { env, body, .. } => {
                if self.check_expr(env, state) == ControlExit::Diverges {
                    return ControlExit::Diverges;
                }
                self.check_expr(body, state)
            }
            TirExprKind::Closure { params, body, .. } => {
                // Mark any outer Task locals captured by this closure as consumed by the closure
                self.mark_captured_locals(body, state);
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
                let exit = self.check_expr(body, &mut closure_state);
                if exit == ControlExit::Normal {
                    self.report_unconsumed_in(&closure_state, &param_ids);
                }
                ControlExit::Normal
            }
        }
    }

    fn check_stmt(
        &mut self,
        stmt: &TirStmt,
        state: &mut FlowState,
        scope_locals: &mut Vec<LocalId>,
    ) -> ControlExit {
        match stmt {
            TirStmt::Let { pat, value, .. } => {
                if self.check_expr(value, state) == ControlExit::Diverges {
                    return ControlExit::Diverges;
                }
                self.bind_pat(pat, value.ty, value.span, state, scope_locals);
                ControlExit::Normal
            }
            TirStmt::Assign { target, value } => {
                // Evaluate RHS first so `t = consume(t)` is valid
                if self.check_expr(value, state) == ControlExit::Diverges {
                    return ControlExit::Diverges;
                }
                if let Some(&track) = state.locals.get(target)
                    && track.state == TaskState::Unconsumed
                {
                    let name = track
                        .name
                        .map_or("<task>", |sym| self.interner.resolve(sym))
                        .to_owned();
                    self.diagnostics.push(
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
                if let Some(&lty) = self.module.local_tys.get(target)
                    && contains_task(self.tys, lty)
                {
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
                if self.check_expr(iter, state) == ControlExit::Diverges {
                    return ControlExit::Diverges;
                }
                let elem_ty = match self.tys.get(iter.ty) {
                    TyKind::Array(elem) => *elem,
                    _ => self.tys.error,
                };
                let pre_loop = state.clone();
                let mut body_state = state.clone();
                let mut iter_locals = Vec::new();
                self.bind_pat(pat, elem_ty, iter.span, &mut body_state, &mut iter_locals);
                let exit = self.check_expr(body, &mut body_state);
                if exit == ControlExit::Normal {
                    self.report_unconsumed_in(&body_state, &iter_locals);
                }
                for lid in iter_locals {
                    body_state.locals.shift_remove(&lid);
                }
                // Loop may run 0 times, so outer tasks remain unconsumed unless already consumed before loop
                *state = pre_loop;
                ControlExit::Normal
            }
            TirStmt::While { cond, body } => {
                if self.check_expr(cond, state) == ControlExit::Diverges {
                    return ControlExit::Diverges;
                }
                let pre_loop = state.clone();
                let mut body_state = state.clone();
                let _ = self.check_expr(body, &mut body_state);
                *state = pre_loop;
                ControlExit::Normal
            }
            TirStmt::Detach { body } => {
                // `detach` runs asynchronously; check its body in a fresh scope while marking captured tasks
                self.mark_captured_locals(body, state);
                let mut detach_state = FlowState::default();
                let _ = self.check_expr(body, &mut detach_state);
                ControlExit::Normal
            }
            TirStmt::Return(expr) => {
                if let Some(e) = expr
                    && self.check_expr(e, state) == ControlExit::Diverges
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
                // Abandoning block-local unconsumed tasks on `break`/`continue` is an error
                self.report_unconsumed_in(state, scope_locals);
                ControlExit::Diverges
            }
            TirStmt::Expr(expr) => {
                let exit = self.check_expr(expr, state);
                if exit == ControlExit::Normal && contains_task(self.tys, expr.ty) {
                    self.diagnostics.push(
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

    fn bind_pat(
        &mut self,
        pat: &TirPat,
        ty: TyId,
        span: Span,
        state: &mut FlowState,
        scope_locals: &mut Vec<LocalId>,
    ) {
        match pat {
            TirPat::Wildcard => {
                if contains_task(self.tys, ty) {
                    self.diagnostics.push(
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
                let local_ty = self.module.local_tys.get(lid).copied().unwrap_or(ty);
                if contains_task(self.tys, local_ty) {
                    state.locals.insert(
                        *lid,
                        LocalTrack {
                            state: TaskState::Unconsumed,
                            span,
                            name: Some(*name),
                        },
                    );
                    if !scope_locals.contains(lid) {
                        scope_locals.push(*lid);
                    }
                }
            }
            TirPat::Tuple(elems) => {
                let elem_tys = match self.tys.get(ty).clone() {
                    TyKind::Tuple(ts) => ts,
                    _ => vec![self.tys.error; elems.len()],
                };
                for (sub, sub_ty) in elems.iter().zip(elem_tys) {
                    self.bind_pat(sub, sub_ty, span, state, scope_locals);
                }
            }
            TirPat::Record { fields, has_rest } => {
                let rec_fields = match self.tys.get(ty).clone() {
                    TyKind::Record(row) => row.fields,
                    _ => fx_index_map(),
                };
                let mut bound = fx_index_set();
                for (fname, sub) in fields {
                    bound.insert(*fname);
                    let fty = rec_fields.get(fname).copied().unwrap_or(self.tys.error);
                    self.bind_pat(sub, fty, span, state, scope_locals);
                }
                if *has_rest {
                    for (&fname, &fty) in &rec_fields {
                        if !bound.contains(&fname) && contains_task(self.tys, fty) {
                            let label = self.interner.resolve(fname).to_owned();
                            self.diagnostics.push(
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
                    let pty = match self.tys.get(ty).clone() {
                        TyKind::Variant(row) => row
                            .cases
                            .get(tag)
                            .copied()
                            .flatten()
                            .unwrap_or(self.tys.error),
                        _ => self.tys.error,
                    };
                    self.bind_pat(sub, pty, span, state, scope_locals);
                }
            }
            TirPat::Or(alts) => {
                for alt in alts {
                    self.bind_pat(alt, ty, span, state, scope_locals);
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
                self.diagnostics.push(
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

    fn mark_captured_locals(&self, expr: &TirExpr, state: &mut FlowState) {
        match &expr.kind {
            TirExprKind::Local(lid) => state.mark_consumed(*lid),
            TirExprKind::Variant { payload, .. } => {
                if let Some(p) = payload {
                    self.mark_captured_locals(p, state);
                }
            }
            TirExprKind::Record { spread, fields } => {
                if let Some(s) = spread {
                    self.mark_captured_locals(s, state);
                }
                for (_, v) in fields {
                    self.mark_captured_locals(v, state);
                }
            }
            TirExprKind::Array(xs) | TirExprKind::Tuple(xs) => {
                for x in xs {
                    self.mark_captured_locals(x, state);
                }
            }
            TirExprKind::Unary { expr: inner, .. }
            | TirExprKind::Throw(inner)
            | TirExprKind::Await(inner)
            | TirExprKind::EffectAdapt { inner, .. } => self.mark_captured_locals(inner, state),
            TirExprKind::Binary { lhs, rhs, .. } => {
                self.mark_captured_locals(lhs, state);
                self.mark_captured_locals(rhs, state);
            }
            TirExprKind::Field { base, .. } => self.mark_captured_locals(base, state),
            TirExprKind::Call { callee, args, .. } => {
                self.mark_captured_locals(callee, state);
                for a in args {
                    self.mark_captured_locals(a, state);
                }
            }
            TirExprKind::Block { stmts, tail } => {
                for s in stmts {
                    self.mark_captured_stmt(s, state);
                }
                if let Some(t) = tail {
                    self.mark_captured_locals(t, state);
                }
            }
            TirExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.mark_captured_locals(cond, state);
                self.mark_captured_locals(then_branch, state);
                if let Some(e) = else_branch {
                    self.mark_captured_locals(e, state);
                }
            }
            TirExprKind::Match {
                scrutinee, arms, ..
            } => {
                self.mark_captured_locals(scrutinee, state);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        self.mark_captured_locals(g, state);
                    }
                    self.mark_captured_locals(&arm.body, state);
                }
            }
            TirExprKind::Try { body, arms, .. } => {
                self.mark_captured_locals(body, state);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        self.mark_captured_locals(g, state);
                    }
                    self.mark_captured_locals(&arm.body, state);
                }
            }
            TirExprKind::Provide { env, body, .. } => {
                self.mark_captured_locals(env, state);
                self.mark_captured_locals(body, state);
            }
            TirExprKind::Closure { body, .. } => self.mark_captured_locals(body, state),
            TirExprKind::Literal(_)
            | TirExprKind::DefRef(_)
            | TirExprKind::StdBuiltin(_)
            | TirExprKind::PerformAsk
            | TirExprKind::Error => {}
        }
    }

    fn mark_captured_stmt(&self, stmt: &TirStmt, state: &mut FlowState) {
        match stmt {
            TirStmt::Let { value, .. }
            | TirStmt::Assign { value, .. }
            | TirStmt::Expr(value)
            | TirStmt::Throw(value)
            | TirStmt::Detach { body: value } => self.mark_captured_locals(value, state),
            TirStmt::For { iter, body, .. } => {
                self.mark_captured_locals(iter, state);
                self.mark_captured_locals(body, state);
            }
            TirStmt::While { cond, body } => {
                self.mark_captured_locals(cond, state);
                self.mark_captured_locals(body, state);
            }
            TirStmt::Return(e) => {
                if let Some(expr) = e {
                    self.mark_captured_locals(expr, state);
                }
            }
            TirStmt::Break | TirStmt::Continue => {}
        }
    }
}
