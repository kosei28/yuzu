//! Direct TIR interpreter for fuel-bounded compile-time evaluation (CTFE).

use std::ops::{Deref, DerefMut};

use yuzu_base::{FxIndexMap, Span, fx_index_map};
use yuzu_diagnostics::ErrorCode;
use yuzu_hir::Literal;
use yuzu_resolve::{DefId, DefKind, LocalId};
use yuzu_ty::{
    ComptimeEnv, ComptimeHost, ComptimeValue, EffectTail, ResolvedBinOp, TirExpr, TirExprKind,
    TirPat, TirStmt, TyKind, canonicalize_bigint_str,
};

use crate::DefaultComptimeEngine;
use crate::budget::{CallFrameGuard, ComptimeError, ConstEvalGuard};
use crate::builtins::eval_std_builtin;
use crate::ops::{eval_binary, eval_unary};
use crate::reflect::eval_meta_field;

/// Normal and structured control-flow outcomes during TIR evaluation (errors use [`ComptimeError`]).
pub(crate) enum EvalFlow {
    Value(ComptimeValue),
    Return(ComptimeValue),
    Break,
    Continue,
}

/// RAII guard restoring shadowed/introduced match-arm bindings on drop while preserving mutations
/// to outer `let mut` variables made inside the arm body.
struct LocalBindingsGuard<'a> {
    env: &'a mut ComptimeEnv,
    saved: Vec<(LocalId, Option<ComptimeValue>)>,
}

impl<'a> LocalBindingsGuard<'a> {
    fn enter(env: &'a mut ComptimeEnv, bound: FxIndexMap<LocalId, ComptimeValue>) -> Self {
        let saved = bound
            .keys()
            .map(|&lid| (lid, env.locals.get(&lid).cloned()))
            .collect();
        for (lid, val) in bound {
            env.locals.insert(lid, val);
        }
        Self { env, saved }
    }
}

impl Deref for LocalBindingsGuard<'_> {
    type Target = ComptimeEnv;

    fn deref(&self) -> &Self::Target {
        self.env
    }
}

impl DerefMut for LocalBindingsGuard<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.env
    }
}

impl Drop for LocalBindingsGuard<'_> {
    fn drop(&mut self) {
        for (lid, prev) in self.saved.drain(..) {
            match prev {
                Some(v) => {
                    self.env.locals.insert(lid, v);
                }
                None => {
                    self.env.locals.shift_remove(&lid);
                }
            }
        }
    }
}

impl DefaultComptimeEngine {
    pub(crate) fn call_tir_fn(
        &mut self,
        host: &mut ComptimeHost<'_>,
        def_id: DefId,
        args: &[ComptimeValue],
        call_span: Span,
    ) -> Result<ComptimeValue, ComptimeError> {
        self.budget.step(call_span)?;

        let Some(tir_fn) = host.tir_fns.get(&def_id) else {
            return Err(ComptimeError::error(
                ErrorCode::E0503,
                "function cannot be evaluated at compile time",
                call_span,
                "not a compile-time evaluable function",
            ));
        };
        if tir_fn.is_async {
            return Err(ComptimeError::error(
                ErrorCode::E0503,
                "`async fn` cannot be evaluated at compile time",
                call_span,
                "async function in comptime",
            ));
        }
        if let Some(&fty) = host.def_tys.get(&def_id)
            && let TyKind::Fn { effects, .. } = host.tys.get(fty)
            && (effects.ask.is_some()
                || effects.throw.is_some()
                || effects.tail != EffectTail::Closed)
        {
            return Err(ComptimeError::error(
                ErrorCode::E0503,
                "effectful function cannot be evaluated at compile time",
                call_span,
                "effects are forbidden in comptime",
            ));
        }
        if tir_fn.params.len() != args.len() {
            return Err(ComptimeError::error(
                ErrorCode::E0301,
                format!(
                    "expected {} argument(s), found {}",
                    tir_fn.params.len(),
                    args.len()
                ),
                call_span,
                "argument count mismatch",
            ));
        }

        let mut env = ComptimeEnv::new();
        for (&(lid, _, _), val) in tir_fn.params.iter().zip(args) {
            env.locals.insert(lid, val.clone());
        }

        let fn_name = host.interner.resolve(tir_fn.name).to_owned();
        let mut frame = CallFrameGuard::enter(self, fn_name, call_span)?;
        let flow = frame.eval_tir_expr(host, &tir_fn.body, &mut env, call_span)?;
        match flow {
            EvalFlow::Value(v) | EvalFlow::Return(v) => Ok(v),
            EvalFlow::Break | EvalFlow::Continue => Err(ComptimeError::error(
                ErrorCode::E0503,
                "unexpected `break`/`continue` escaping comptime function",
                call_span,
                "invalid comptime control flow",
            )),
        }
    }

    pub(crate) fn eval_tir_expr(
        &mut self,
        host: &mut ComptimeHost<'_>,
        expr: &TirExpr,
        env: &mut ComptimeEnv,
        call_span: Span,
    ) -> Result<EvalFlow, ComptimeError> {
        let span = expr.span;
        self.budget.step(span)?;

        match &expr.kind {
            TirExprKind::Literal(lit) => Ok(EvalFlow::Value(match lit {
                Literal::Unit => ComptimeValue::Unit,
                Literal::Bool(b) => ComptimeValue::Bool(*b),
                Literal::Int(n) => ComptimeValue::Int(*n),
                Literal::Float(f) => ComptimeValue::Float(*f),
                Literal::BigInt(raw) => ComptimeValue::BigInt(canonicalize_bigint_str(raw)),
                Literal::String(s) => ComptimeValue::String(s.clone()),
            })),
            TirExprKind::Local(lid) => {
                let Some(v) = env.locals.get(lid) else {
                    return Err(ComptimeError::error(
                        ErrorCode::E0503,
                        "runtime variable cannot be evaluated at compile time",
                        span,
                        "not a compile-time constant",
                    ));
                };
                self.budget.charge_value_nodes(v, span)?;
                Ok(EvalFlow::Value(v.clone()))
            }
            TirExprKind::DefRef(def_id) => self.eval_def_ref(host, *def_id, span, call_span),
            TirExprKind::Variant { tag, payload } => {
                let p = if let Some(p_expr) = payload {
                    match self.eval_tir_expr(host, p_expr, env, call_span)? {
                        EvalFlow::Value(v) => Some(Box::new(v)),
                        other => return Ok(other),
                    }
                } else {
                    None
                };
                Ok(EvalFlow::Value(ComptimeValue::Variant {
                    tag: *tag,
                    payload: p,
                }))
            }
            TirExprKind::Tuple(elems) => {
                let mut vals = Vec::with_capacity(elems.len());
                for e in elems {
                    match self.eval_tir_expr(host, e, env, call_span)? {
                        EvalFlow::Value(v) => vals.push(v),
                        other => return Ok(other),
                    }
                }
                Ok(EvalFlow::Value(ComptimeValue::Tuple(vals)))
            }
            TirExprKind::Array(elems) => {
                let mut vals = Vec::with_capacity(elems.len());
                for e in elems {
                    match self.eval_tir_expr(host, e, env, call_span)? {
                        EvalFlow::Value(v) => vals.push(v),
                        other => return Ok(other),
                    }
                }
                Ok(EvalFlow::Value(ComptimeValue::Array(vals)))
            }
            TirExprKind::Record { spread, fields } => {
                let mut map = fx_index_map();
                if let Some(sp) = spread {
                    match self.eval_tir_expr(host, sp, env, call_span)? {
                        EvalFlow::Value(ComptimeValue::Record(base)) => map = base,
                        EvalFlow::Value(_) => {
                            return Err(ComptimeError::error(
                                ErrorCode::E0503,
                                "comptime record spread requires a record value",
                                span,
                                "expected record",
                            ));
                        }
                        other => return Ok(other),
                    }
                }
                for (k, v_expr) in fields {
                    match self.eval_tir_expr(host, v_expr, env, call_span)? {
                        EvalFlow::Value(v) => {
                            map.insert(*k, v);
                        }
                        other => return Ok(other),
                    }
                }
                Ok(EvalFlow::Value(ComptimeValue::Record(map)))
            }
            TirExprKind::Field { base, field } => {
                let base_val = match self.eval_tir_expr(host, base, env, call_span)? {
                    EvalFlow::Value(v) => v,
                    other => return Ok(other),
                };
                let fname = host.interner.resolve(*field).to_owned();
                match base_val {
                    ComptimeValue::Record(mut map) => {
                        if let Some(v) = map.shift_remove(field) {
                            Ok(EvalFlow::Value(v))
                        } else {
                            Err(ComptimeError::error(
                                ErrorCode::E0310,
                                format!("record has no field `{fname}`"),
                                span,
                                "unknown field",
                            ))
                        }
                    }
                    other => eval_meta_field(other, &fname, span).map(EvalFlow::Value),
                }
            }
            TirExprKind::Unary { op, expr: inner } => {
                let val = match self.eval_tir_expr(host, inner, env, call_span)? {
                    EvalFlow::Value(v) => v,
                    other => return Ok(other),
                };
                eval_unary(*op, val, span).map(EvalFlow::Value)
            }
            TirExprKind::Binary { op, lhs, rhs } => {
                // Short-circuit `&&` and `||`.
                if matches!(op, ResolvedBinOp::BoolAnd | ResolvedBinOp::BoolOr) {
                    let lv = match self.eval_tir_expr(host, lhs, env, call_span)? {
                        EvalFlow::Value(ComptimeValue::Bool(b)) => b,
                        EvalFlow::Value(_) => {
                            return Err(ComptimeError::error(
                                ErrorCode::E0503,
                                "logical operator requires `Bool` in comptime",
                                span,
                                "expected `Bool`",
                            ));
                        }
                        other => return Ok(other),
                    };
                    if (*op == ResolvedBinOp::BoolAnd && !lv)
                        || (*op == ResolvedBinOp::BoolOr && lv)
                    {
                        return Ok(EvalFlow::Value(ComptimeValue::Bool(lv)));
                    }
                    return self.eval_tir_expr(host, rhs, env, call_span);
                }
                let lv = match self.eval_tir_expr(host, lhs, env, call_span)? {
                    EvalFlow::Value(v) => v,
                    other => return Ok(other),
                };
                let rv = match self.eval_tir_expr(host, rhs, env, call_span)? {
                    EvalFlow::Value(v) => v,
                    other => return Ok(other),
                };
                eval_binary(&mut self.budget, *op, lv, rv, span).map(EvalFlow::Value)
            }
            TirExprKind::Call { callee, args, .. } => {
                let mut arg_vals = Vec::with_capacity(args.len());
                for a in args {
                    match self.eval_tir_expr(host, a, env, call_span)? {
                        EvalFlow::Value(v) => arg_vals.push(v),
                        other => return Ok(other),
                    }
                }
                match &callee.kind {
                    TirExprKind::StdBuiltin(builtin) => {
                        eval_std_builtin(self, host, *builtin, &arg_vals, span, call_span)
                            .map(EvalFlow::Value)
                    }
                    TirExprKind::DefRef(def_id) => self
                        .call_tir_fn(host, *def_id, &arg_vals, call_span)
                        .map(EvalFlow::Value),
                    _ => Err(ComptimeError::error(
                        ErrorCode::E0503,
                        "only pure functions and compile-time builtins can be called in comptime",
                        span,
                        "not callable at compile time",
                    )),
                }
            }
            TirExprKind::Block { stmts, tail } => {
                for stmt in stmts {
                    match self.eval_tir_stmt(host, stmt, env, span, call_span)? {
                        EvalFlow::Value(_) => {}
                        other => return Ok(other),
                    }
                }
                if let Some(t) = tail {
                    self.eval_tir_expr(host, t, env, call_span)
                } else {
                    Ok(EvalFlow::Value(ComptimeValue::Unit))
                }
            }
            TirExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let cv = match self.eval_tir_expr(host, cond, env, call_span)? {
                    EvalFlow::Value(ComptimeValue::Bool(b)) => b,
                    EvalFlow::Value(_) => {
                        return Err(ComptimeError::error(
                            ErrorCode::E0503,
                            "`if` condition must evaluate to `Bool` at compile time",
                            span,
                            "expected `Bool`",
                        ));
                    }
                    other => return Ok(other),
                };
                if cv {
                    self.eval_tir_expr(host, then_branch, env, call_span)
                } else if let Some(eb) = else_branch {
                    self.eval_tir_expr(host, eb, env, call_span)
                } else {
                    Ok(EvalFlow::Value(ComptimeValue::Unit))
                }
            }
            TirExprKind::Match {
                scrutinee, arms, ..
            } => {
                let scrut = match self.eval_tir_expr(host, scrutinee, env, call_span)? {
                    EvalFlow::Value(v) => v,
                    other => return Ok(other),
                };
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        let mut pending = vec![(&arm.pat, &scrut)];
                        let arm_ctx = GuardedArmCtx {
                            guard: g,
                            body: &arm.body,
                            call_span,
                        };
                        if let Some(flow) = self.try_eval_guarded_pat_list(
                            host,
                            &mut pending,
                            &arm_ctx,
                            env,
                            &fx_index_map(),
                        )? {
                            return Ok(flow);
                        }
                    } else {
                        let mut bound = fx_index_map();
                        if match_tir_pat(&arm.pat, &scrut, &mut bound) {
                            let mut arm_env = LocalBindingsGuard::enter(env, bound);
                            return self.eval_tir_expr(host, &arm.body, &mut arm_env, call_span);
                        }
                    }
                }
                Err(ComptimeError::error(
                    ErrorCode::E0503,
                    "non-exhaustive `match` encountered during comptime evaluation",
                    span,
                    "no arm matched",
                ))
            }
            TirExprKind::Await(_) => Err(ComptimeError::error(
                ErrorCode::E0503,
                "`await` is not allowed in compile-time evaluation",
                span,
                "async operation in comptime",
            )),
            TirExprKind::Throw(_) => Err(ComptimeError::error(
                ErrorCode::E0503,
                "`throw` is not allowed in compile-time evaluation",
                span,
                "forbidden in comptime",
            )),
            TirExprKind::StdBuiltin(_)
            | TirExprKind::Try { .. }
            | TirExprKind::PerformAsk
            | TirExprKind::Provide { .. }
            | TirExprKind::Closure { .. }
            | TirExprKind::EffectAdapt { .. }
            | TirExprKind::Error => Err(ComptimeError::error(
                ErrorCode::E0503,
                "expression is not supported in compile-time evaluation",
                span,
                "not a compile-time expression",
            )),
        }
    }

    fn eval_def_ref(
        &mut self,
        host: &mut ComptimeHost<'_>,
        def_id: DefId,
        span: Span,
        call_span: Span,
    ) -> Result<EvalFlow, ComptimeError> {
        let kind = host.resolved.defs.get(def_id.0 as usize).map(|d| d.kind);
        if kind != Some(DefKind::Const) {
            return Err(ComptimeError::error(
                ErrorCode::E0503,
                "expression is not a compile-time constant",
                span,
                "cannot evaluate at compile time",
            ));
        }

        if let Some(v) = self.const_cache.get(&def_id) {
            self.budget.charge_value_nodes(v, span)?;
            return Ok(EvalFlow::Value(v.clone()));
        }

        // Absent from `tir_consts` despite dependency pre-checking means the `const` is currently
        // being type-checked on the active call stack (cyclic constant reference).
        let Some(tir_const) = host.tir_consts.get(&def_id) else {
            return Err(ComptimeError::error(
                ErrorCode::E0501,
                "cyclic `const` evaluation detected",
                span,
                "cyclic constant",
            ));
        };

        let mut guard = ConstEvalGuard::enter(self, def_id, span)?;
        let mut c_env = ComptimeEnv::new();
        let res_flow = guard.eval_tir_expr(host, &tir_const.value, &mut c_env, call_span)?;
        match res_flow {
            EvalFlow::Value(v) => {
                guard.const_cache.insert(def_id, v.clone());
                Ok(EvalFlow::Value(v))
            }
            EvalFlow::Return(_) | EvalFlow::Break | EvalFlow::Continue => {
                Err(ComptimeError::error(
                    ErrorCode::E0503,
                    "unexpected control flow in `const` initializer",
                    span,
                    "invalid comptime control flow",
                ))
            }
        }
    }

    fn eval_tir_stmt(
        &mut self,
        host: &mut ComptimeHost<'_>,
        stmt: &TirStmt,
        env: &mut ComptimeEnv,
        block_span: Span,
        call_span: Span,
    ) -> Result<EvalFlow, ComptimeError> {
        self.budget.step(block_span)?;
        match stmt {
            TirStmt::Let { pat, value, .. } => {
                let val = match self.eval_tir_expr(host, value, env, call_span)? {
                    EvalFlow::Value(v) => v,
                    other => return Ok(other),
                };
                let mut bound = fx_index_map();
                if !match_tir_pat(pat, &val, &mut bound) {
                    return Err(ComptimeError::error(
                        ErrorCode::E0503,
                        "pattern match failed in comptime `let` statement",
                        value.span,
                        "pattern mismatch",
                    ));
                }
                for (lid, v) in bound {
                    env.locals.insert(lid, v);
                }
                Ok(EvalFlow::Value(ComptimeValue::Unit))
            }
            TirStmt::Assign { target, value } => {
                let val = match self.eval_tir_expr(host, value, env, call_span)? {
                    EvalFlow::Value(v) => v,
                    other => return Ok(other),
                };
                env.locals.insert(*target, val);
                Ok(EvalFlow::Value(ComptimeValue::Unit))
            }
            TirStmt::For { pat, iter, body } => {
                let elems = match self.eval_tir_expr(host, iter, env, call_span)? {
                    EvalFlow::Value(ComptimeValue::Array(xs)) => xs,
                    EvalFlow::Value(_) => {
                        return Err(ComptimeError::error(
                            ErrorCode::E0503,
                            "`for` iterable must evaluate to `Array` at compile time",
                            iter.span,
                            "expected `Array`",
                        ));
                    }
                    other => return Ok(other),
                };
                for item in elems {
                    self.budget.step(body.span)?;
                    let mut bound = fx_index_map();
                    if !match_tir_pat(pat, &item, &mut bound) {
                        return Err(ComptimeError::error(
                            ErrorCode::E0503,
                            "pattern match failed in comptime `for` loop",
                            iter.span,
                            "pattern mismatch",
                        ));
                    }
                    for (lid, v) in bound {
                        env.locals.insert(lid, v);
                    }
                    match self.eval_tir_expr(host, body, env, call_span)? {
                        EvalFlow::Value(_) | EvalFlow::Continue => {}
                        EvalFlow::Break => break,
                        EvalFlow::Return(v) => return Ok(EvalFlow::Return(v)),
                    }
                }
                Ok(EvalFlow::Value(ComptimeValue::Unit))
            }
            TirStmt::While { cond, body } => {
                loop {
                    self.budget.step(cond.span)?;
                    let cv = match self.eval_tir_expr(host, cond, env, call_span)? {
                        EvalFlow::Value(ComptimeValue::Bool(b)) => b,
                        EvalFlow::Value(_) => {
                            return Err(ComptimeError::error(
                                ErrorCode::E0503,
                                "`while` condition must evaluate to `Bool` at compile time",
                                cond.span,
                                "expected `Bool`",
                            ));
                        }
                        other => return Ok(other),
                    };
                    if !cv {
                        break;
                    }
                    match self.eval_tir_expr(host, body, env, call_span)? {
                        EvalFlow::Value(_) | EvalFlow::Continue => {}
                        EvalFlow::Break => break,
                        EvalFlow::Return(v) => return Ok(EvalFlow::Return(v)),
                    }
                }
                Ok(EvalFlow::Value(ComptimeValue::Unit))
            }
            TirStmt::Return(expr) => {
                let val = if let Some(e) = expr {
                    match self.eval_tir_expr(host, e, env, call_span)? {
                        EvalFlow::Value(v) => v,
                        other => return Ok(other),
                    }
                } else {
                    ComptimeValue::Unit
                };
                Ok(EvalFlow::Return(val))
            }
            TirStmt::Break => Ok(EvalFlow::Break),
            TirStmt::Continue => Ok(EvalFlow::Continue),
            TirStmt::Expr(e) => self.eval_tir_expr(host, e, env, call_span),
            TirStmt::Throw(e) => Err(ComptimeError::error(
                ErrorCode::E0503,
                "`throw` is not allowed in compile-time evaluation",
                e.span,
                "forbidden in comptime",
            )),
        }
    }
}

pub(crate) fn match_tir_pat(
    pat: &TirPat,
    val: &ComptimeValue,
    bound: &mut FxIndexMap<LocalId, ComptimeValue>,
) -> bool {
    match pat {
        TirPat::Wildcard => true,
        TirPat::Ident(lid, _) => {
            bound.insert(*lid, val.clone());
            true
        }
        TirPat::Literal(lit) => match (lit, val) {
            (Literal::Unit, ComptimeValue::Unit) => true,
            (Literal::Bool(a), ComptimeValue::Bool(b)) => a == b,
            (Literal::Int(a), ComptimeValue::Int(b)) => a == b,
            (Literal::Float(a), ComptimeValue::Float(b)) => a == b,
            (Literal::BigInt(a), ComptimeValue::BigInt(b)) => {
                canonicalize_bigint_str(a) == canonicalize_bigint_str(b)
            }
            (Literal::String(a), ComptimeValue::String(b)) => a == b,
            _ => false,
        },
        TirPat::Variant { tag, payload } => {
            let ComptimeValue::Variant {
                tag: vtag,
                payload: vpayload,
            } = val
            else {
                return false;
            };
            if tag != vtag {
                return false;
            }
            match (payload, vpayload) {
                (Some(sub), Some(vp)) => match_tir_pat(sub, vp, bound),
                (None, None) => true,
                _ => false,
            }
        }
        TirPat::Tuple(elems) => {
            let ComptimeValue::Tuple(vals) = val else {
                return false;
            };
            if elems.len() != vals.len() {
                return false;
            }
            elems
                .iter()
                .zip(vals)
                .all(|(p, v)| match_tir_pat(p, v, bound))
        }
        TirPat::Record { fields, .. } => {
            let ComptimeValue::Record(map) = val else {
                return false;
            };
            fields
                .iter()
                .all(|(k, sub)| map.get(k).is_some_and(|fv| match_tir_pat(sub, fv, bound)))
        }
        TirPat::Or(alts) => {
            for alt in alts {
                let mut attempt = bound.clone();
                if match_tir_pat(alt, val, &mut attempt) {
                    *bound = attempt;
                    return true;
                }
            }
            false
        }
    }
}

struct GuardedArmCtx<'a> {
    guard: &'a TirExpr,
    body: &'a TirExpr,
    call_span: Span,
}

impl DefaultComptimeEngine {
    /// Lazily explores all matching binding assignments for a guarded `match` arm in left-to-right
    /// OR-alternative order, charging `FuelBudget` per step and short-circuiting on the first
    /// candidate whose guard evaluates to `true`.
    fn try_eval_guarded_pat_list<'a>(
        &mut self,
        host: &mut ComptimeHost<'_>,
        pending: &mut Vec<(&'a TirPat, &'a ComptimeValue)>,
        arm: &GuardedArmCtx<'_>,
        env: &mut ComptimeEnv,
        bound: &FxIndexMap<LocalId, ComptimeValue>,
    ) -> Result<Option<EvalFlow>, ComptimeError> {
        self.budget.step(arm.guard.span)?;
        let Some((pat, val)) = pending.pop() else {
            let mut arm_env = LocalBindingsGuard::enter(env, bound.clone());
            let guard_ok = match self.eval_tir_expr(host, arm.guard, &mut arm_env, arm.call_span)? {
                EvalFlow::Value(ComptimeValue::Bool(b)) => b,
                EvalFlow::Value(_) => {
                    return Err(ComptimeError::error(
                        ErrorCode::E0503,
                        "match guard must evaluate to `Bool` at compile time",
                        arm.guard.span,
                        "expected `Bool`",
                    ));
                }
                other => return Ok(Some(other)),
            };
            if guard_ok {
                return self
                    .eval_tir_expr(host, arm.body, &mut arm_env, arm.call_span)
                    .map(Some);
            }
            return Ok(None);
        };

        let result = match pat {
            TirPat::Wildcard => self.try_eval_guarded_pat_list(host, pending, arm, env, bound),
            TirPat::Literal(_) => {
                let mut tmp = fx_index_map();
                if match_tir_pat(pat, val, &mut tmp) {
                    self.try_eval_guarded_pat_list(host, pending, arm, env, bound)
                } else {
                    Ok(None)
                }
            }
            TirPat::Ident(lid, _) => {
                let mut next = bound.clone();
                next.insert(*lid, val.clone());
                self.try_eval_guarded_pat_list(host, pending, arm, env, &next)
            }
            TirPat::Variant { tag, payload } => {
                if let ComptimeValue::Variant {
                    tag: vtag,
                    payload: vpayload,
                } = val
                    && tag == vtag
                {
                    match (payload, vpayload) {
                        (Some(sub), Some(vp)) => {
                            pending.push((sub, vp));
                            let res =
                                self.try_eval_guarded_pat_list(host, pending, arm, env, bound);
                            pending.pop();
                            res
                        }
                        (None, None) => {
                            self.try_eval_guarded_pat_list(host, pending, arm, env, bound)
                        }
                        _ => Ok(None),
                    }
                } else {
                    Ok(None)
                }
            }
            TirPat::Tuple(elems) => {
                if let ComptimeValue::Tuple(vals) = val
                    && elems.len() == vals.len()
                {
                    let saved = pending.len();
                    for (p, v) in elems.iter().zip(vals).rev() {
                        pending.push((p, v));
                    }
                    let res = self.try_eval_guarded_pat_list(host, pending, arm, env, bound);
                    pending.truncate(saved);
                    res
                } else {
                    Ok(None)
                }
            }
            TirPat::Record { fields, .. } => {
                if let ComptimeValue::Record(map) = val {
                    let saved = pending.len();
                    let mut all_present = true;
                    for (k, sub) in fields.iter().rev() {
                        if let Some(fv) = map.get(k) {
                            pending.push((sub, fv));
                        } else {
                            all_present = false;
                            break;
                        }
                    }
                    let res = if all_present {
                        self.try_eval_guarded_pat_list(host, pending, arm, env, bound)
                    } else {
                        Ok(None)
                    };
                    pending.truncate(saved);
                    res
                } else {
                    Ok(None)
                }
            }
            TirPat::Or(alts) => {
                let mut found = None;
                for alt in alts {
                    pending.push((alt, val));
                    let res = self.try_eval_guarded_pat_list(host, pending, arm, env, bound);
                    pending.pop();
                    if let Some(flow) = res? {
                        found = Some(flow);
                        break;
                    }
                }
                Ok(found)
            }
        };

        pending.push((pat, val));
        result
    }
}
