//! Deterministic fuel-bounded compile-time evaluation (CTFE), `std:type` reflection with
//! opaque-type boundary enforcement, and on-demand specialization cache for Yuzu.
//!
//! # Preconditions
//! - Depends only on `yuzu_base`, `yuzu_diagnostics`, `yuzu_hir`, `yuzu_resolve`, `yuzu_ty`, and `num-bigint`.
//! - Implements [`yuzu_ty::ComptimeEngine`] via Dependency Inversion (DIP).
//!
//! # Postconditions
//! - Always terminates within [`FuelBudget`] (`E0501` on step/depth limit, `E0504` on specialization limit).
//! - Never leaks the underlying representation of an `opaque type` outside its defining module (`E0510`/`E0511`).

#![forbid(unsafe_code)]

use std::str::FromStr;

use num_bigint::BigInt;
use yuzu_base::{FileId, FxIndexMap, Span, fx_index_map};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::*;
use yuzu_resolve::{DefId, DefKind, LocalId, Res, StdBuiltinFn};
use yuzu_ty::{
    ComptimeEngine, ComptimeEnv, ComptimeHost, ComptimeValue, FuelBudget, SpecializeKey,
    SpecializeReserve, SpecializedFnInfo, TyId, TyInterner, TyKind,
};

const MAX_SAFE_INT: i128 = yuzu_base::MAX_SAFE_INT as i128;
const MAX_COMPTIME_VALUE_NODES: usize = 65_536;
const MAX_COMPTIME_TOTAL_NODES: usize = 524_288;
const SPECULATIVE_STEP_CAP: u64 = 10_000;

fn count_value_nodes(val: &ComptimeValue, limit: usize) -> Option<usize> {
    let mut count = 0usize;
    let mut stack = vec![val];
    while let Some(cur) = stack.pop() {
        count += 1;
        if count > limit {
            return None;
        }
        match cur {
            ComptimeValue::Variant {
                payload: Some(p), ..
            }
            | ComptimeValue::Opaque { inner: p, .. } => stack.push(p),
            ComptimeValue::Tuple(xs) | ComptimeValue::Array(xs) => {
                for x in xs {
                    stack.push(x);
                }
            }
            ComptimeValue::Record(fields) => {
                for v in fields.values() {
                    stack.push(v);
                }
            }
            ComptimeValue::String(s) | ComptimeValue::BigInt(s) => {
                let extra = s.len() / 64;
                count = count.checked_add(extra)?;
                if count > limit {
                    return None;
                }
            }
            ComptimeValue::Unit
            | ComptimeValue::Bool(_)
            | ComptimeValue::Int(_)
            | ComptimeValue::Float(_)
            | ComptimeValue::Variant { payload: None, .. }
            | ComptimeValue::TypeVal(_)
            | ComptimeValue::FieldMeta { .. }
            | ComptimeValue::VariantMeta { .. } => {}
        }
    }
    Some(count)
}

/// Default deterministic CTFE interpreter & specialization cache injected by `yuzu_driver`.
#[derive(Clone, Debug)]
pub struct DefaultComptimeEngine {
    pub budget: FuelBudget,
    specializations: FxIndexMap<SpecializeKey, SpecializedFnInfo>,
    const_cache: FxIndexMap<DefId, ComptimeValue>,
    eval_in_progress_consts: Vec<DefId>,
    call_depth: u32,
    call_stack: Vec<(String, Span)>,
    allocated_nodes: usize,
}

impl Default for DefaultComptimeEngine {
    fn default() -> Self {
        Self::new(FuelBudget::default())
    }
}

impl DefaultComptimeEngine {
    #[must_use]
    pub fn new(budget: FuelBudget) -> Self {
        Self {
            budget,
            specializations: fx_index_map(),
            const_cache: fx_index_map(),
            eval_in_progress_consts: Vec::new(),
            call_depth: 0,
            call_stack: Vec::new(),
            allocated_nodes: 0,
        }
    }
}

enum EvalFlow {
    Value(ComptimeValue),
    Return(ComptimeValue),
    Break,
    Continue,
    Error,
}

impl ComptimeEngine for DefaultComptimeEngine {
    fn eval_comptime_fn(
        &mut self,
        host: &mut ComptimeHost<'_>,
        def_id: DefId,
        args: &[ComptimeValue],
        call_span: Span,
    ) -> Option<ComptimeValue> {
        self.call_comptime_fn(host, def_id, args, call_span)
    }

    fn eval_expr(
        &mut self,
        host: &mut ComptimeHost<'_>,
        file: FileId,
        expr_id: ExprId,
        env: &ComptimeEnv,
        call_span: Span,
    ) -> Option<ComptimeValue> {
        let mut local_env = env.clone();
        match self.eval_expr_inner(host, file, expr_id, &mut local_env, call_span) {
            EvalFlow::Value(v) => Some(v),
            EvalFlow::Return(_) => {
                host.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0503,
                        "unexpected `return` in compile-time expression",
                    )
                    .with_primary_label(call_span, "invalid comptime control flow"),
                );
                None
            }
            EvalFlow::Break | EvalFlow::Continue => {
                host.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0503,
                        "unexpected `break`/`continue` in compile-time expression",
                    )
                    .with_primary_label(call_span, "invalid comptime control flow"),
                );
                None
            }
            EvalFlow::Error => None,
        }
    }

    fn eval_expr_speculative(
        &mut self,
        host: &mut ComptimeHost<'_>,
        file: FileId,
        expr_id: ExprId,
        env: &ComptimeEnv,
        call_span: Span,
    ) -> Option<ComptimeValue> {
        let saved_steps = self.budget.remaining_steps;
        let saved_nodes = self.allocated_nodes;
        let cap = saved_steps.min(SPECULATIVE_STEP_CAP);
        self.budget.remaining_steps = cap;
        let mut scratch_diags = Vec::new();
        let mut scratch_host = ComptimeHost {
            hirs: host.hirs,
            resolved: host.resolved,
            tys: host.tys,
            interner: host.interner,
            transparent_scopes: host.transparent_scopes,
            shorthand_record_exprs: host.shorthand_record_exprs,
            checking_defs: host.checking_defs,
            diagnostics: &mut scratch_diags,
        };
        let mut local_env = env.clone();
        let res =
            match self.eval_expr_inner(&mut scratch_host, file, expr_id, &mut local_env, call_span)
            {
                EvalFlow::Value(v) if scratch_diags.is_empty() => Some(v),
                _ => None,
            };
        if res.is_some() {
            let used = cap.saturating_sub(self.budget.remaining_steps);
            self.budget.remaining_steps = saved_steps.saturating_sub(used);
        } else {
            self.budget.remaining_steps = saved_steps;
            self.allocated_nodes = saved_nodes;
        }
        res
    }

    fn reserve_specialization(
        &mut self,
        host: &mut ComptimeHost<'_>,
        key: SpecializeKey,
        span: Span,
    ) -> SpecializeReserve {
        if let Some(existing) = self.specializations.get(&key) {
            return SpecializeReserve::Hit(existing.clone());
        }
        let count = u32::try_from(self.specializations.len()).unwrap_or(u32::MAX);
        if count >= self.budget.max_specializations {
            host.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0504,
                    format!(
                        "comptime specialization limit ({}) exceeded (possible infinite generic expansion)",
                        self.budget.max_specializations
                    ),
                )
                .with_primary_label(span, "specialization limit exceeded here"),
            );
            return SpecializeReserve::LimitExceeded;
        }
        SpecializeReserve::Reserved
    }

    fn record_specialization(&mut self, key: SpecializeKey, info: SpecializedFnInfo) {
        self.specializations.insert(key, info);
    }

    fn remove_specialization(&mut self, key: &SpecializeKey) {
        self.specializations.shift_remove(key);
    }

    fn get_specialization(&self, key: &SpecializeKey) -> Option<SpecializedFnInfo> {
        self.specializations.get(key).cloned()
    }

    fn consume_fuel_step(&mut self, host: &mut ComptimeHost<'_>, span: Span) -> bool {
        self.step(host, span)
    }

    fn resolve_type_decl(
        &mut self,
        host: &mut ComptimeHost<'_>,
        target_ty: TyId,
        decl_name: &str,
        span: Span,
        emit_error: bool,
    ) -> Option<DefId> {
        resolve_decl_in_type_module(host, target_ty, decl_name, span, emit_error)
    }
}

impl DefaultComptimeEngine {
    fn charge_value_nodes(
        &mut self,
        host: &mut ComptimeHost<'_>,
        val: &ComptimeValue,
        span: Span,
    ) -> bool {
        let remaining_total = MAX_COMPTIME_TOTAL_NODES.saturating_sub(self.allocated_nodes);
        let limit = MAX_COMPTIME_VALUE_NODES.min(remaining_total);
        if let Some(count) = count_value_nodes(val, limit) {
            self.allocated_nodes = self.allocated_nodes.saturating_add(count);
            true
        } else {
            host.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0501,
                    "comptime value size limit exceeded (possible exponential value growth)",
                )
                .with_primary_label(span, "comptime value memory budget exceeded"),
            );
            false
        }
    }

    fn step(&mut self, host: &mut ComptimeHost<'_>, span: Span) -> bool {
        if self.budget.consume_step() {
            return true;
        }
        let mut diag = Diagnostic::error(
            ErrorCode::E0501,
            "comptime evaluation step limit exceeded (possible infinite loop)",
        );
        if let Some((_, top_call_span)) = self.call_stack.first() {
            diag = diag
                .with_primary_label(
                    *top_call_span,
                    "comptime fuel exhausted while evaluating this call",
                )
                .with_secondary_label(span, "evaluation stopped here");
        } else {
            diag = diag.with_primary_label(span, "comptime fuel exhausted here");
        }
        if !self.call_stack.is_empty() {
            let trace: Vec<String> = self.call_stack.iter().map(|(n, _)| n.clone()).collect();
            diag = diag.with_note(format!("comptime call stack: {}", trace.join(" -> ")));
        }
        host.diagnostics.push(diag);
        false
    }

    fn call_comptime_fn(
        &mut self,
        host: &mut ComptimeHost<'_>,
        def_id: DefId,
        args: &[ComptimeValue],
        call_span: Span,
    ) -> Option<ComptimeValue> {
        if !self.step(host, call_span) {
            return None;
        }
        if self.call_depth >= self.budget.max_call_depth {
            host.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0501,
                    format!(
                        "comptime call depth limit ({}) exceeded (possible infinite recursion)",
                        self.budget.max_call_depth
                    ),
                )
                .with_primary_label(call_span, "comptime recursion limit reached"),
            );
            return None;
        }

        let def_info = host.resolved.defs.get(def_id.0 as usize)?.clone();
        let item_id = def_info.item_id?;
        let hir = *host.hirs.get(&def_info.file)?;
        let rf = host.resolved.files.get(&def_info.file)?;
        let ItemKind::Fn(f) = &hir.items[item_id].kind else {
            host.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0503,
                    "cannot evaluate non-function item at compile time",
                )
                .with_primary_label(call_span, "not a function"),
            );
            return None;
        };
        if f.kind == FnKind::Async {
            host.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0503,
                    "`async fn` cannot be evaluated at compile time",
                )
                .with_primary_label(call_span, "async function in comptime"),
            );
            return None;
        }
        if !f.sig.effects.is_empty() {
            host.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0503,
                    "effectful function cannot be evaluated at compile time",
                )
                .with_primary_label(call_span, "effects are forbidden in comptime"),
            );
            return None;
        }
        if f.sig.params.len() != args.len() {
            host.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0301,
                    format!(
                        "expected {} argument(s), found {}",
                        f.sig.params.len(),
                        args.len()
                    ),
                )
                .with_primary_label(call_span, "argument count mismatch"),
            );
            return None;
        }

        let mut env = ComptimeEnv::new();
        for (idx, val) in args.iter().enumerate() {
            if let Some(&lid) = rf.param_locals.get(&(item_id, idx)) {
                env.locals.insert(lid, val.clone());
            }
        }

        let fn_name = f.name.map_or_else(
            || "<unnamed>".to_owned(),
            |s| host.interner.resolve(s).to_owned(),
        );
        let body_id = f.body;
        let file = def_info.file;

        self.call_depth += 1;
        self.call_stack.push((fn_name, call_span));
        let flow = self.eval_expr_inner(host, file, body_id, &mut env, call_span);
        self.call_stack.pop();
        self.call_depth -= 1;

        match flow {
            EvalFlow::Value(v) | EvalFlow::Return(v) => Some(v),
            EvalFlow::Break | EvalFlow::Continue => {
                host.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0503,
                        "unexpected `break`/`continue` escaping comptime function",
                    )
                    .with_primary_label(call_span, "invalid comptime control flow"),
                );
                None
            }
            EvalFlow::Error => None,
        }
    }

    fn eval_expr_inner(
        &mut self,
        host: &mut ComptimeHost<'_>,
        file: FileId,
        expr_id: ExprId,
        env: &mut ComptimeEnv,
        call_span: Span,
    ) -> EvalFlow {
        let Some(&hir) = host.hirs.get(&file) else {
            return EvalFlow::Error;
        };
        let span = hir.source_map.expr_span(expr_id);
        if !self.step(host, span) {
            return EvalFlow::Error;
        }

        match &hir.exprs[expr_id] {
            Expr::Literal(lit) => EvalFlow::Value(match lit {
                Literal::Unit => ComptimeValue::Unit,
                Literal::Bool(b) => ComptimeValue::Bool(*b),
                Literal::Int(n) => ComptimeValue::Int(*n),
                Literal::Float(f) => ComptimeValue::Float(*f),
                Literal::BigInt(raw) => ComptimeValue::BigInt(raw.clone()),
                Literal::String(s) => ComptimeValue::String(s.clone()),
            }),
            Expr::Path(_) => {
                let res = host
                    .resolved
                    .files
                    .get(&file)
                    .and_then(|rf| rf.expr_res.get(&expr_id).copied())
                    .unwrap_or(Res::Error);
                match res {
                    Res::Local(lid) => {
                        if let Some(v) = env.locals.get(&lid) {
                            if !self.charge_value_nodes(host, v, span) {
                                return EvalFlow::Error;
                            }
                            EvalFlow::Value(v.clone())
                        } else {
                            host.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0503,
                                    "runtime variable cannot be evaluated at compile time",
                                )
                                .with_primary_label(span, "not a compile-time constant"),
                            );
                            EvalFlow::Error
                        }
                    }
                    Res::TypeParam(tp_id) => {
                        if let Some(&ty) = env.type_params.get(&tp_id) {
                            EvalFlow::Value(ComptimeValue::TypeVal(ty))
                        } else {
                            host.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0503,
                                    "unresolved `comptime` type parameter",
                                )
                                .with_primary_label(
                                    span,
                                    "type parameter has no concrete type here",
                                ),
                            );
                            EvalFlow::Error
                        }
                    }
                    Res::Def(DefKind::Const, def_id) => {
                        if let Some(v) = self.const_cache.get(&def_id) {
                            let remaining_total =
                                MAX_COMPTIME_TOTAL_NODES.saturating_sub(self.allocated_nodes);
                            let limit = MAX_COMPTIME_VALUE_NODES.min(remaining_total);
                            match count_value_nodes(v, limit) {
                                Some(n) => {
                                    self.allocated_nodes = self.allocated_nodes.saturating_add(n);
                                    return EvalFlow::Value(v.clone());
                                }
                                None => {
                                    host.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0501,
                                            "comptime value size limit exceeded (possible exponential value growth)",
                                        )
                                        .with_primary_label(span, "comptime value memory budget exceeded"),
                                    );
                                    return EvalFlow::Error;
                                }
                            }
                        }
                        if self.eval_in_progress_consts.contains(&def_id)
                            || host.checking_defs.contains(&def_id)
                        {
                            host.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0501,
                                    "cyclic `const` evaluation detected",
                                )
                                .with_primary_label(span, "cyclic constant"),
                            );
                            return EvalFlow::Error;
                        }
                        let Some(dinfo) = host.resolved.defs.get(def_id.0 as usize).cloned() else {
                            return EvalFlow::Error;
                        };
                        let Some(item_id) = dinfo.item_id else {
                            return EvalFlow::Error;
                        };
                        let Some(&c_hir) = host.hirs.get(&dinfo.file) else {
                            return EvalFlow::Error;
                        };
                        let ItemKind::Const(c) = &c_hir.items[item_id].kind else {
                            return EvalFlow::Error;
                        };
                        let val_expr = c.value;
                        self.eval_in_progress_consts.push(def_id);
                        let mut c_env = ComptimeEnv::new();
                        let res_flow =
                            self.eval_expr_inner(host, dinfo.file, val_expr, &mut c_env, call_span);
                        self.eval_in_progress_consts.pop();
                        match res_flow {
                            EvalFlow::Value(v) => {
                                self.const_cache.insert(def_id, v.clone());
                                EvalFlow::Value(v)
                            }
                            EvalFlow::Return(_) => {
                                host.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0503,
                                        "unexpected `return` in `const` initializer",
                                    )
                                    .with_primary_label(span, "invalid comptime control flow"),
                                );
                                EvalFlow::Error
                            }
                            other => other,
                        }
                    }
                    _ => {
                        host.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0503,
                                "expression is not a compile-time constant",
                            )
                            .with_primary_label(span, "cannot evaluate at compile time"),
                        );
                        EvalFlow::Error
                    }
                }
            }
            Expr::Variant { tag, payload } => {
                let p = if let Some(p_id) = payload {
                    match self.eval_expr_inner(host, file, *p_id, env, call_span) {
                        EvalFlow::Value(v) => Some(Box::new(v)),
                        other => return other,
                    }
                } else {
                    None
                };
                EvalFlow::Value(ComptimeValue::Variant {
                    tag: *tag,
                    payload: p,
                })
            }
            Expr::Tuple(elems) => {
                let mut vals = Vec::with_capacity(elems.len());
                for &e in elems {
                    match self.eval_expr_inner(host, file, e, env, call_span) {
                        EvalFlow::Value(v) => vals.push(v),
                        other => return other,
                    }
                }
                EvalFlow::Value(ComptimeValue::Tuple(vals))
            }
            Expr::Array(elems) => {
                let mut vals = Vec::with_capacity(elems.len());
                for &e in elems {
                    match self.eval_expr_inner(host, file, e, env, call_span) {
                        EvalFlow::Value(v) => vals.push(v),
                        other => return other,
                    }
                }
                EvalFlow::Value(ComptimeValue::Array(vals))
            }
            Expr::Record { spread, fields } => {
                let mut map = fx_index_map();
                if let Some(sp) = spread {
                    match self.eval_expr_inner(host, file, *sp, env, call_span) {
                        EvalFlow::Value(ComptimeValue::Record(base)) => map = base,
                        EvalFlow::Value(_) => {
                            host.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0503,
                                    "comptime record spread requires a record value",
                                )
                                .with_primary_label(span, "expected record"),
                            );
                            return EvalFlow::Error;
                        }
                        other => return other,
                    }
                }
                for &(k, v_id) in fields {
                    match self.eval_expr_inner(host, file, v_id, env, call_span) {
                        EvalFlow::Value(v) => {
                            map.insert(k, v);
                        }
                        other => return other,
                    }
                }
                EvalFlow::Value(ComptimeValue::Record(map))
            }
            Expr::Field { base, field } => {
                let base_val = match self.eval_expr_inner(host, file, *base, env, call_span) {
                    EvalFlow::Value(v) => v,
                    other => return other,
                };
                let fname = host.interner.resolve(*field);
                match base_val {
                    ComptimeValue::Record(mut map) => {
                        if let Some(v) = map.shift_remove(field) {
                            EvalFlow::Value(v)
                        } else {
                            host.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0310,
                                    format!("record has no field `{fname}`"),
                                )
                                .with_primary_label(span, "unknown field"),
                            );
                            EvalFlow::Error
                        }
                    }
                    ComptimeValue::FieldMeta { name, ty } => match fname {
                        "name" => EvalFlow::Value(ComptimeValue::String(name)),
                        "ty" => EvalFlow::Value(ComptimeValue::TypeVal(ty)),
                        _ => {
                            host.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0310,
                                    format!("`FieldMeta` has no field `{fname}` (expected `name` or `ty`)"),
                                )
                                .with_primary_label(span, "unknown field"),
                            );
                            EvalFlow::Error
                        }
                    },
                    ComptimeValue::VariantMeta {
                        tag,
                        has_payload,
                        payload_ty,
                    } => match fname {
                        "tag" => EvalFlow::Value(ComptimeValue::String(tag)),
                        "hasPayload" => EvalFlow::Value(ComptimeValue::Bool(has_payload)),
                        "payloadTy" => {
                            if let Some(pty) = payload_ty {
                                EvalFlow::Value(ComptimeValue::TypeVal(pty))
                            } else {
                                host.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0510,
                                        format!("variant `#{tag}` has no payload type"),
                                    )
                                    .with_primary_label(span, "no payload on variant"),
                                );
                                EvalFlow::Error
                            }
                        }
                        _ => {
                            host.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0310,
                                    format!("`VariantMeta` has no field `{fname}`"),
                                )
                                .with_primary_label(span, "unknown field"),
                            );
                            EvalFlow::Error
                        }
                    },
                    _ => {
                        host.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0503,
                                format!(
                                    "cannot access field `{fname}` on non-record comptime value"
                                ),
                            )
                            .with_primary_label(span, "not a record"),
                        );
                        EvalFlow::Error
                    }
                }
            }
            Expr::Unary { op, expr } => {
                let inner = match self.eval_expr_inner(host, file, *expr, env, call_span) {
                    EvalFlow::Value(v) => v,
                    other => return other,
                };
                match (op, inner) {
                    (UnaryOp::Not, ComptimeValue::Bool(b)) => {
                        EvalFlow::Value(ComptimeValue::Bool(!b))
                    }
                    (UnaryOp::Neg, ComptimeValue::Int(n)) => {
                        let neg = -i128::from(n);
                        if !(-MAX_SAFE_INT..=MAX_SAFE_INT).contains(&neg) {
                            host.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0503,
                                    "comptime `Int` negation overflowed IEEE 754 safe integer range",
                                )
                                .with_primary_label(span, "integer overflow"),
                            );
                            return EvalFlow::Error;
                        }
                        EvalFlow::Value(ComptimeValue::Int(neg as i64))
                    }
                    (UnaryOp::Neg, ComptimeValue::Float(f)) => {
                        EvalFlow::Value(ComptimeValue::Float(-f))
                    }
                    (UnaryOp::Neg, ComptimeValue::BigInt(raw)) => {
                        let Ok(bi) = BigInt::from_str(&raw) else {
                            host.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0503,
                                    "invalid `BigInt` value in compile-time negation",
                                )
                                .with_primary_label(span, "invalid `BigInt`"),
                            );
                            return EvalFlow::Error;
                        };
                        EvalFlow::Value(ComptimeValue::BigInt((-bi).to_string()))
                    }
                    (UnaryOp::Await, _) => {
                        host.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0503,
                                "`await` is not allowed in compile-time evaluation",
                            )
                            .with_primary_label(span, "async operation in comptime"),
                        );
                        EvalFlow::Error
                    }
                    _ => {
                        host.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0503,
                                "invalid unary operand in compile-time expression",
                            )
                            .with_primary_label(span, "invalid comptime operand"),
                        );
                        EvalFlow::Error
                    }
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                // Short-circuit `&&` and `||`
                if matches!(op, BinaryOp::And | BinaryOp::Or) {
                    let lv = match self.eval_expr_inner(host, file, *lhs, env, call_span) {
                        EvalFlow::Value(ComptimeValue::Bool(b)) => b,
                        EvalFlow::Value(_) => {
                            host.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0503,
                                    "logical operator requires `Bool` in comptime",
                                )
                                .with_primary_label(span, "expected `Bool`"),
                            );
                            return EvalFlow::Error;
                        }
                        other => return other,
                    };
                    if (*op == BinaryOp::And && !lv) || (*op == BinaryOp::Or && lv) {
                        return EvalFlow::Value(ComptimeValue::Bool(lv));
                    }
                    return self.eval_expr_inner(host, file, *rhs, env, call_span);
                }
                let lv = match self.eval_expr_inner(host, file, *lhs, env, call_span) {
                    EvalFlow::Value(v) => v,
                    other => return other,
                };
                let rv = match self.eval_expr_inner(host, file, *rhs, env, call_span) {
                    EvalFlow::Value(v) => v,
                    other => return other,
                };
                self.eval_binary(host, *op, lv, rv, span)
            }
            Expr::Call { callee, args, .. } => {
                self.eval_call(host, file, *callee, args, env, span, call_span)
            }
            Expr::Block { stmts, tail } => {
                if stmts.is_empty()
                    && let Some(t) = tail
                    && let Some(&field_sym) = host.shorthand_record_exprs.get(&(file, expr_id))
                {
                    let val = match self.eval_expr_inner(host, file, *t, env, call_span) {
                        EvalFlow::Value(v) => v,
                        other => return other,
                    };
                    let mut map = fx_index_map();
                    map.insert(field_sym, val);
                    return EvalFlow::Value(ComptimeValue::Record(map));
                }
                for &sid in stmts {
                    match self.eval_stmt(host, file, sid, env, call_span) {
                        EvalFlow::Value(_) => {}
                        other => return other,
                    }
                }
                if let Some(t) = tail {
                    self.eval_expr_inner(host, file, *t, env, call_span)
                } else {
                    EvalFlow::Value(ComptimeValue::Unit)
                }
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                let cv = match self.eval_expr_inner(host, file, *cond, env, call_span) {
                    EvalFlow::Value(ComptimeValue::Bool(b)) => b,
                    EvalFlow::Value(_) => {
                        host.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0503,
                                "`if` condition must evaluate to `Bool` at compile time",
                            )
                            .with_primary_label(span, "expected `Bool`"),
                        );
                        return EvalFlow::Error;
                    }
                    other => return other,
                };
                if cv {
                    self.eval_expr_inner(host, file, *then_branch, env, call_span)
                } else if let Some(eb) = else_branch {
                    self.eval_expr_inner(host, file, *eb, env, call_span)
                } else {
                    EvalFlow::Value(ComptimeValue::Unit)
                }
            }
            Expr::Match { scrutinee, arms } => {
                let scrut = match self.eval_expr_inner(host, file, *scrutinee, env, call_span) {
                    EvalFlow::Value(v) => v,
                    other => return other,
                };
                let arms_clone = arms.clone();
                for arm in &arms_clone {
                    let mut bound = fx_index_map();
                    if self.match_pat(host, file, arm.pat, &scrut, &mut bound) {
                        // Save ONLY the specific bindings shadowed/introduced by this match arm
                        // so mutations to outer `let mut` variables inside `arm.body` survive!
                        let saved: Vec<(LocalId, Option<ComptimeValue>)> = bound
                            .keys()
                            .map(|&lid| (lid, env.locals.get(&lid).cloned()))
                            .collect();
                        for (lid, val) in bound {
                            env.locals.insert(lid, val);
                        }
                        let guard_ok = if let Some(g) = arm.guard {
                            match self.eval_expr_inner(host, file, g, env, call_span) {
                                EvalFlow::Value(ComptimeValue::Bool(b)) => b,
                                EvalFlow::Value(_) => {
                                    restore_bound_locals(&mut env.locals, saved);
                                    return EvalFlow::Error;
                                }
                                other => {
                                    restore_bound_locals(&mut env.locals, saved);
                                    return other;
                                }
                            }
                        } else {
                            true
                        };
                        if guard_ok {
                            let res = self.eval_expr_inner(host, file, arm.body, env, call_span);
                            restore_bound_locals(&mut env.locals, saved);
                            return res;
                        }
                        restore_bound_locals(&mut env.locals, saved);
                    }
                }
                host.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0503,
                        "non-exhaustive `match` encountered during comptime evaluation",
                    )
                    .with_primary_label(span, "no arm matched"),
                );
                EvalFlow::Error
            }
            Expr::Try { .. }
            | Expr::PerformAsk
            | Expr::Provide { .. }
            | Expr::Throw(_)
            | Expr::Closure { .. }
            | Expr::Missing => {
                host.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0503,
                        "expression is not supported in compile-time evaluation",
                    )
                    .with_primary_label(span, "not a compile-time expression"),
                );
                EvalFlow::Error
            }
        }
    }

    fn eval_stmt(
        &mut self,
        host: &mut ComptimeHost<'_>,
        file: FileId,
        stmt_id: StmtId,
        env: &mut ComptimeEnv,
        call_span: Span,
    ) -> EvalFlow {
        let Some(&hir) = host.hirs.get(&file) else {
            return EvalFlow::Error;
        };
        let span = hir.source_map.stmt_span(stmt_id);
        if !self.step(host, span) {
            return EvalFlow::Error;
        }
        match &hir.stmts[stmt_id] {
            Stmt::Let { pat, value, .. } => {
                let val = match self.eval_expr_inner(host, file, *value, env, call_span) {
                    EvalFlow::Value(v) => v,
                    other => return other,
                };
                let mut bound = fx_index_map();
                if !self.match_pat(host, file, *pat, &val, &mut bound) {
                    host.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0503,
                            "pattern match failed in comptime `let` statement",
                        )
                        .with_primary_label(span, "pattern mismatch"),
                    );
                    return EvalFlow::Error;
                }
                for (lid, v) in bound {
                    env.locals.insert(lid, v);
                }
                EvalFlow::Value(ComptimeValue::Unit)
            }
            Stmt::Const(c) => {
                let val = match self.eval_expr_inner(host, file, c.value, env, call_span) {
                    EvalFlow::Value(v) => v,
                    other => return other,
                };
                if let Some(&lid) = host
                    .resolved
                    .files
                    .get(&file)
                    .and_then(|rf| rf.stmt_locals.get(&stmt_id))
                {
                    env.locals.insert(lid, val);
                }
                EvalFlow::Value(ComptimeValue::Unit)
            }
            Stmt::Assign { value, .. } => {
                let val = match self.eval_expr_inner(host, file, *value, env, call_span) {
                    EvalFlow::Value(v) => v,
                    other => return other,
                };
                if let Some(&lid) = host
                    .resolved
                    .files
                    .get(&file)
                    .and_then(|rf| rf.assign_targets.get(&stmt_id))
                {
                    env.locals.insert(lid, val);
                }
                EvalFlow::Value(ComptimeValue::Unit)
            }
            Stmt::For {
                pat, iter, body, ..
            } => {
                let elems = match self.eval_expr_inner(host, file, *iter, env, call_span) {
                    EvalFlow::Value(ComptimeValue::Array(xs)) => xs,
                    EvalFlow::Value(_) => {
                        host.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0503,
                                "`for` iterable must evaluate to `Array` at compile time",
                            )
                            .with_primary_label(span, "expected `Array`"),
                        );
                        return EvalFlow::Error;
                    }
                    other => return other,
                };
                for item in elems {
                    if !self.step(host, span) {
                        return EvalFlow::Error;
                    }
                    let mut bound = fx_index_map();
                    if !self.match_pat(host, file, *pat, &item, &mut bound) {
                        return EvalFlow::Error;
                    }
                    for (lid, v) in bound {
                        env.locals.insert(lid, v);
                    }
                    match self.eval_expr_inner(host, file, *body, env, call_span) {
                        EvalFlow::Value(_) | EvalFlow::Continue => {}
                        EvalFlow::Break => break,
                        EvalFlow::Return(v) => return EvalFlow::Return(v),
                        EvalFlow::Error => return EvalFlow::Error,
                    }
                }
                EvalFlow::Value(ComptimeValue::Unit)
            }
            Stmt::While { cond, body } => {
                loop {
                    if !self.step(host, span) {
                        return EvalFlow::Error;
                    }
                    let cv = match self.eval_expr_inner(host, file, *cond, env, call_span) {
                        EvalFlow::Value(ComptimeValue::Bool(b)) => b,
                        EvalFlow::Value(_) => {
                            host.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0503,
                                    "`while` condition must evaluate to `Bool` at compile time",
                                )
                                .with_primary_label(span, "expected `Bool`"),
                            );
                            return EvalFlow::Error;
                        }
                        other => return other,
                    };
                    if !cv {
                        break;
                    }
                    match self.eval_expr_inner(host, file, *body, env, call_span) {
                        EvalFlow::Value(_) | EvalFlow::Continue => {}
                        EvalFlow::Break => break,
                        EvalFlow::Return(v) => return EvalFlow::Return(v),
                        EvalFlow::Error => return EvalFlow::Error,
                    }
                }
                EvalFlow::Value(ComptimeValue::Unit)
            }
            Stmt::Return(expr) => {
                let val = if let Some(e) = expr {
                    match self.eval_expr_inner(host, file, *e, env, call_span) {
                        EvalFlow::Value(v) => v,
                        other => return other,
                    }
                } else {
                    ComptimeValue::Unit
                };
                EvalFlow::Return(val)
            }
            Stmt::Break => EvalFlow::Break,
            Stmt::Continue => EvalFlow::Continue,
            Stmt::Expr(e) => self.eval_expr_inner(host, file, *e, env, call_span),
            Stmt::Throw(_) => {
                host.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0503,
                        "`throw` is not allowed in compile-time evaluation",
                    )
                    .with_primary_label(span, "forbidden in comptime"),
                );
                EvalFlow::Error
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_call(
        &mut self,
        host: &mut ComptimeHost<'_>,
        file: FileId,
        callee: ExprId,
        args: &[ExprId],
        env: &mut ComptimeEnv,
        span: Span,
        call_span: Span,
    ) -> EvalFlow {
        let callee_res = host
            .resolved
            .files
            .get(&file)
            .and_then(|rf| rf.expr_res.get(&callee).copied())
            .unwrap_or(Res::Error);

        let mut arg_vals = Vec::with_capacity(args.len());
        for &a in args {
            match self.eval_expr_inner(host, file, a, env, call_span) {
                EvalFlow::Value(v) => arg_vals.push(v),
                other => return other,
            }
        }

        match callee_res {
            Res::StdFn(StdBuiltinFn::CompileError) => {
                let msg = match arg_vals.first() {
                    Some(ComptimeValue::String(s)) => s.clone(),
                    _ => "compile-time error triggered".to_owned(),
                };
                host.diagnostics.push(
                    Diagnostic::error(ErrorCode::E0502, msg)
                        .with_primary_label(call_span, "compile-time check failed here")
                        .with_secondary_label(span, "`Compile::error` called here"),
                );
                EvalFlow::Error
            }
            Res::StdFn(builtin) => self.eval_std_builtin(host, builtin, &arg_vals, span),
            Res::Def(DefKind::Fn, def_id) => {
                match self.call_comptime_fn(host, def_id, &arg_vals, call_span) {
                    Some(v) => EvalFlow::Value(v),
                    None => EvalFlow::Error,
                }
            }
            _ => {
                host.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0503,
                        "only pure functions and compile-time builtins can be called in comptime",
                    )
                    .with_primary_label(span, "not callable at compile time"),
                );
                EvalFlow::Error
            }
        }
    }

    fn eval_std_builtin(
        &mut self,
        host: &mut ComptimeHost<'_>,
        builtin: StdBuiltinFn,
        args: &[ComptimeValue],
        span: Span,
    ) -> EvalFlow {
        match builtin {
            StdBuiltinFn::IntDiv => match (args.first(), args.get(1)) {
                (Some(ComptimeValue::Int(a)), Some(ComptimeValue::Int(b))) => {
                    if *b == 0 {
                        let none = host.interner.intern("None");
                        EvalFlow::Value(ComptimeValue::Variant {
                            tag: none,
                            payload: None,
                        })
                    } else {
                        let some = host.interner.intern("Some");
                        EvalFlow::Value(ComptimeValue::Variant {
                            tag: some,
                            payload: Some(Box::new(ComptimeValue::Int(a / b))),
                        })
                    }
                }
                _ => EvalFlow::Error,
            },
            StdBuiltinFn::IntRem => match (args.first(), args.get(1)) {
                (Some(ComptimeValue::Int(a)), Some(ComptimeValue::Int(b))) => {
                    if *b == 0 {
                        let none = host.interner.intern("None");
                        EvalFlow::Value(ComptimeValue::Variant {
                            tag: none,
                            payload: None,
                        })
                    } else {
                        let some = host.interner.intern("Some");
                        EvalFlow::Value(ComptimeValue::Variant {
                            tag: some,
                            payload: Some(Box::new(ComptimeValue::Int(a % b))),
                        })
                    }
                }
                _ => EvalFlow::Error,
            },
            StdBuiltinFn::StringLen => match args.first() {
                Some(ComptimeValue::String(s)) => {
                    let len = i64::try_from(s.encode_utf16().count()).unwrap_or(i64::MAX);
                    EvalFlow::Value(ComptimeValue::Int(len))
                }
                _ => EvalFlow::Error,
            },
            StdBuiltinFn::StringContains => match (args.first(), args.get(1)) {
                (Some(ComptimeValue::String(hay)), Some(ComptimeValue::String(needle))) => {
                    EvalFlow::Value(ComptimeValue::Bool(hay.contains(needle.as_str())))
                }
                _ => EvalFlow::Error,
            },
            StdBuiltinFn::ArrayLen => match args.first() {
                Some(ComptimeValue::Array(xs)) => {
                    let len = i64::try_from(xs.len()).unwrap_or(i64::MAX);
                    EvalFlow::Value(ComptimeValue::Int(len))
                }
                _ => EvalFlow::Error,
            },
            StdBuiltinFn::ArrayGet => match (args.first(), args.get(1)) {
                (Some(ComptimeValue::Array(xs)), Some(ComptimeValue::Int(idx))) => {
                    let item = usize::try_from(*idx).ok().and_then(|i| xs.get(i)).cloned();
                    match item {
                        Some(v) => {
                            let some = host.interner.intern("Some");
                            EvalFlow::Value(ComptimeValue::Variant {
                                tag: some,
                                payload: Some(Box::new(v)),
                            })
                        }
                        None => {
                            let none = host.interner.intern("None");
                            EvalFlow::Value(ComptimeValue::Variant {
                                tag: none,
                                payload: None,
                            })
                        }
                    }
                }
                _ => EvalFlow::Error,
            },
            // `std:type` reflection API (strict opaque boundary protection per spec §7.2 & comptime.md §3.2)
            StdBuiltinFn::TypeIsOpaque => {
                let Some(ty) = expect_type_val(host, args.first(), span) else {
                    return EvalFlow::Error;
                };
                let head = expand_aliases_only(host.tys, ty);
                EvalFlow::Value(ComptimeValue::Bool(matches!(
                    host.tys.get(head),
                    TyKind::Opaque { .. }
                )))
            }
            StdBuiltinFn::TypeIsRecord => {
                let Some(ty) = expect_type_val(host, args.first(), span) else {
                    return EvalFlow::Error;
                };
                let head = expand_aliases_only(host.tys, ty);
                EvalFlow::Value(ComptimeValue::Bool(matches!(
                    host.tys.get(head),
                    TyKind::Record(_)
                )))
            }
            StdBuiltinFn::TypeFields => {
                let Some(ty) = expect_type_val(host, args.first(), span) else {
                    return EvalFlow::Error;
                };
                let head = expand_aliases_only(host.tys, ty);
                match host.tys.get(head).clone() {
                    TyKind::Record(row) => {
                        let metas = row
                            .fields
                            .into_iter()
                            .map(|(sym, fty)| ComptimeValue::FieldMeta {
                                name: host.interner.resolve(sym).to_owned(),
                                ty: fty,
                            })
                            .collect();
                        EvalFlow::Value(ComptimeValue::Array(metas))
                    }
                    _ => {
                        let ty_str = host.tys.display(head, host.interner);
                        host.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0510,
                                format!("`Type::fields` requires a record type, found `{ty_str}`"),
                            )
                            .with_primary_label(
                                span,
                                "invalid reflection target (opaque types cannot be inspected)",
                            ),
                        );
                        EvalFlow::Error
                    }
                }
            }
            StdBuiltinFn::TypeIsVariant => {
                let Some(ty) = expect_type_val(host, args.first(), span) else {
                    return EvalFlow::Error;
                };
                let head = expand_aliases_only(host.tys, ty);
                EvalFlow::Value(ComptimeValue::Bool(matches!(
                    host.tys.get(head),
                    TyKind::Variant(_)
                )))
            }
            StdBuiltinFn::TypeVariants => {
                let Some(ty) = expect_type_val(host, args.first(), span) else {
                    return EvalFlow::Error;
                };
                let head = expand_aliases_only(host.tys, ty);
                match host.tys.get(head).clone() {
                    TyKind::Variant(row) => {
                        let metas = row
                            .cases
                            .into_iter()
                            .map(|(sym, pty)| ComptimeValue::VariantMeta {
                                tag: host.interner.resolve(sym).to_owned(),
                                has_payload: pty.is_some(),
                                payload_ty: pty,
                            })
                            .collect();
                        EvalFlow::Value(ComptimeValue::Array(metas))
                    }
                    _ => {
                        let ty_str = host.tys.display(head, host.interner);
                        host.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0510,
                                format!(
                                    "`Type::variants` requires a variant type, found `{ty_str}`"
                                ),
                            )
                            .with_primary_label(span, "invalid reflection target"),
                        );
                        EvalFlow::Error
                    }
                }
            }
            StdBuiltinFn::TypeIsOption => {
                let Some(ty) = expect_type_val(host, args.first(), span) else {
                    return EvalFlow::Error;
                };
                let head = expand_aliases_only(host.tys, ty);
                EvalFlow::Value(ComptimeValue::Bool(
                    extract_option_inner(host.tys, host.interner, head).is_some(),
                ))
            }
            StdBuiltinFn::TypeInner => {
                let Some(ty) = expect_type_val(host, args.first(), span) else {
                    return EvalFlow::Error;
                };
                let head = expand_aliases_only(host.tys, ty);
                if let Some(inner) = extract_option_inner(host.tys, host.interner, head) {
                    EvalFlow::Value(ComptimeValue::TypeVal(inner))
                } else if let TyKind::Array(elem) = host.tys.get(head) {
                    EvalFlow::Value(ComptimeValue::TypeVal(*elem))
                } else {
                    let ty_str = host.tys.display(head, host.interner);
                    host.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0510,
                            format!(
                                "`Type::inner` requires `Option<T>` or `Array<T>`, found `{ty_str}`"
                            ),
                        )
                        .with_primary_label(span, "invalid reflection target"),
                    );
                    EvalFlow::Error
                }
            }
            StdBuiltinFn::TypeIsArray => {
                let Some(ty) = expect_type_val(host, args.first(), span) else {
                    return EvalFlow::Error;
                };
                let head = expand_aliases_only(host.tys, ty);
                EvalFlow::Value(ComptimeValue::Bool(matches!(
                    host.tys.get(head),
                    TyKind::Array(_)
                )))
            }
            StdBuiltinFn::TypeIsTuple => {
                let Some(ty) = expect_type_val(host, args.first(), span) else {
                    return EvalFlow::Error;
                };
                let head = expand_aliases_only(host.tys, ty);
                EvalFlow::Value(ComptimeValue::Bool(matches!(
                    host.tys.get(head),
                    TyKind::Tuple(_)
                )))
            }
            StdBuiltinFn::TypeIsDict => {
                let Some(ty) = expect_type_val(host, args.first(), span) else {
                    return EvalFlow::Error;
                };
                let head = expand_aliases_only(host.tys, ty);
                EvalFlow::Value(ComptimeValue::Bool(matches!(
                    host.tys.get(head),
                    TyKind::Dict(_, _)
                )))
            }
            StdBuiltinFn::TypeIsPrimitive => {
                let Some(ty) = expect_type_val(host, args.first(), span) else {
                    return EvalFlow::Error;
                };
                let head = expand_aliases_only(host.tys, ty);
                EvalFlow::Value(ComptimeValue::Bool(matches!(
                    host.tys.get(head),
                    TyKind::Unit
                        | TyKind::Bool
                        | TyKind::Int
                        | TyKind::Float
                        | TyKind::BigInt
                        | TyKind::String
                )))
            }
            StdBuiltinFn::TypeHasDecl => {
                let Some(ty) = expect_type_val(host, args.first(), span) else {
                    return EvalFlow::Error;
                };
                let Some(ComptimeValue::String(name)) = args.get(1) else {
                    host.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0510,
                            "`Type::hasDecl` expects a compile-time `String` declaration name",
                        )
                        .with_primary_label(span, "expected `String`"),
                    );
                    return EvalFlow::Error;
                };
                let found = resolve_decl_in_type_module(host, ty, name, span, false).is_some();
                EvalFlow::Value(ComptimeValue::Bool(found))
            }
            StdBuiltinFn::TypeCallDecl => {
                let Some(ty) = expect_type_val(host, args.first(), span) else {
                    return EvalFlow::Error;
                };
                let Some(ComptimeValue::String(name)) = args.get(1) else {
                    host.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0510,
                            "`Type::callDecl` expects a compile-time `String` declaration name",
                        )
                        .with_primary_label(span, "expected `String`"),
                    );
                    return EvalFlow::Error;
                };
                let Some(def_id) = resolve_decl_in_type_module(host, ty, name, span, true) else {
                    return EvalFlow::Error;
                };
                let extra_args = args.get(2..).unwrap_or(&[]);
                match self.call_comptime_fn(host, def_id, extra_args, span) {
                    Some(v) => EvalFlow::Value(v),
                    None => EvalFlow::Error,
                }
            }
            _ => {
                host.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0503,
                        "standard library function cannot be evaluated during pure CTFE",
                    )
                    .with_primary_label(span, "not supported in CTFE"),
                );
                EvalFlow::Error
            }
        }
    }

    fn eval_binary(
        &mut self,
        host: &mut ComptimeHost<'_>,
        op: BinaryOp,
        lhs: ComptimeValue,
        rhs: ComptimeValue,
        span: Span,
    ) -> EvalFlow {
        match (op, lhs, rhs) {
            (BinaryOp::Add, ComptimeValue::Int(a), ComptimeValue::Int(b)) => {
                checked_int_result(host, i128::from(a) + i128::from(b), span)
            }
            (BinaryOp::Sub, ComptimeValue::Int(a), ComptimeValue::Int(b)) => {
                checked_int_result(host, i128::from(a) - i128::from(b), span)
            }
            (BinaryOp::Mul, ComptimeValue::Int(a), ComptimeValue::Int(b)) => {
                checked_int_result(host, i128::from(a) * i128::from(b), span)
            }
            (BinaryOp::Div, ComptimeValue::Int(a), ComptimeValue::Int(b)) => {
                let q = if b == 0 { 0 } else { a / b };
                EvalFlow::Value(ComptimeValue::Int(q))
            }
            (BinaryOp::Add, ComptimeValue::Float(a), ComptimeValue::Float(b)) => {
                EvalFlow::Value(ComptimeValue::Float(a + b))
            }
            (BinaryOp::Sub, ComptimeValue::Float(a), ComptimeValue::Float(b)) => {
                EvalFlow::Value(ComptimeValue::Float(a - b))
            }
            (BinaryOp::Mul, ComptimeValue::Float(a), ComptimeValue::Float(b)) => {
                EvalFlow::Value(ComptimeValue::Float(a * b))
            }
            (BinaryOp::Div, ComptimeValue::Float(a), ComptimeValue::Float(b)) => {
                EvalFlow::Value(ComptimeValue::Float(a / b))
            }
            (BinaryOp::Add, ComptimeValue::BigInt(a), ComptimeValue::BigInt(b)) => {
                bigint_binop(host, a, b, false, |x, y| x + y, span)
            }
            (BinaryOp::Sub, ComptimeValue::BigInt(a), ComptimeValue::BigInt(b)) => {
                bigint_binop(host, a, b, false, |x, y| x - y, span)
            }
            (BinaryOp::Mul, ComptimeValue::BigInt(a), ComptimeValue::BigInt(b)) => {
                bigint_binop(host, a, b, true, |x, y| x * y, span)
            }
            (BinaryOp::Concat, ComptimeValue::String(a), ComptimeValue::String(b)) => {
                if a.len().saturating_add(b.len()) > 1_048_576 {
                    host.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0501,
                            "comptime `String` exceeded maximum compile-time length (1 MiB)",
                        )
                        .with_primary_label(span, "comptime memory limit exceeded"),
                    );
                    return EvalFlow::Error;
                }
                let val = ComptimeValue::String(format!("{a}{b}"));
                if !self.charge_value_nodes(host, &val, span) {
                    return EvalFlow::Error;
                }
                EvalFlow::Value(val)
            }
            (BinaryOp::Concat, ComptimeValue::Array(mut a), ComptimeValue::Array(b)) => {
                if a.len().saturating_add(b.len()) > 65_536 {
                    host.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0501,
                            "comptime `Array` exceeded maximum compile-time length (65536 elements)",
                        )
                        .with_primary_label(span, "comptime memory limit exceeded"),
                    );
                    return EvalFlow::Error;
                }
                a.extend(b);
                let val = ComptimeValue::Array(a);
                if !self.charge_value_nodes(host, &val, span) {
                    return EvalFlow::Error;
                }
                EvalFlow::Value(val)
            }
            (BinaryOp::Eq, a, b) => EvalFlow::Value(ComptimeValue::Bool(a == b)),
            (BinaryOp::Neq, a, b) => EvalFlow::Value(ComptimeValue::Bool(a != b)),
            (BinaryOp::Lt, ComptimeValue::Int(a), ComptimeValue::Int(b)) => {
                EvalFlow::Value(ComptimeValue::Bool(a < b))
            }
            (BinaryOp::LtEq, ComptimeValue::Int(a), ComptimeValue::Int(b)) => {
                EvalFlow::Value(ComptimeValue::Bool(a <= b))
            }
            (BinaryOp::Gt, ComptimeValue::Int(a), ComptimeValue::Int(b)) => {
                EvalFlow::Value(ComptimeValue::Bool(a > b))
            }
            (BinaryOp::GtEq, ComptimeValue::Int(a), ComptimeValue::Int(b)) => {
                EvalFlow::Value(ComptimeValue::Bool(a >= b))
            }
            (BinaryOp::Lt, ComptimeValue::Float(a), ComptimeValue::Float(b)) => {
                EvalFlow::Value(ComptimeValue::Bool(a < b))
            }
            (BinaryOp::LtEq, ComptimeValue::Float(a), ComptimeValue::Float(b)) => {
                EvalFlow::Value(ComptimeValue::Bool(a <= b))
            }
            (BinaryOp::Gt, ComptimeValue::Float(a), ComptimeValue::Float(b)) => {
                EvalFlow::Value(ComptimeValue::Bool(a > b))
            }
            (BinaryOp::GtEq, ComptimeValue::Float(a), ComptimeValue::Float(b)) => {
                EvalFlow::Value(ComptimeValue::Bool(a >= b))
            }
            (BinaryOp::Lt, ComptimeValue::String(a), ComptimeValue::String(b)) => EvalFlow::Value(
                ComptimeValue::Bool(a.encode_utf16().cmp(b.encode_utf16()).is_lt()),
            ),
            (BinaryOp::LtEq, ComptimeValue::String(a), ComptimeValue::String(b)) => {
                EvalFlow::Value(ComptimeValue::Bool(
                    a.encode_utf16().cmp(b.encode_utf16()).is_le(),
                ))
            }
            (BinaryOp::Gt, ComptimeValue::String(a), ComptimeValue::String(b)) => EvalFlow::Value(
                ComptimeValue::Bool(a.encode_utf16().cmp(b.encode_utf16()).is_gt()),
            ),
            (BinaryOp::GtEq, ComptimeValue::String(a), ComptimeValue::String(b)) => {
                EvalFlow::Value(ComptimeValue::Bool(
                    a.encode_utf16().cmp(b.encode_utf16()).is_ge(),
                ))
            }
            (BinaryOp::Lt, ComptimeValue::BigInt(a), ComptimeValue::BigInt(b)) => {
                bigint_cmp(host, a, b, |x, y| x < y, span)
            }
            (BinaryOp::LtEq, ComptimeValue::BigInt(a), ComptimeValue::BigInt(b)) => {
                bigint_cmp(host, a, b, |x, y| x <= y, span)
            }
            (BinaryOp::Gt, ComptimeValue::BigInt(a), ComptimeValue::BigInt(b)) => {
                bigint_cmp(host, a, b, |x, y| x > y, span)
            }
            (BinaryOp::GtEq, ComptimeValue::BigInt(a), ComptimeValue::BigInt(b)) => {
                bigint_cmp(host, a, b, |x, y| x >= y, span)
            }
            _ => {
                host.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0503,
                        "invalid binary operation in compile-time expression",
                    )
                    .with_primary_label(span, "invalid comptime operator"),
                );
                EvalFlow::Error
            }
        }
    }

    fn match_pat(
        &self,
        host: &ComptimeHost<'_>,
        file: FileId,
        pat_id: PatId,
        val: &ComptimeValue,
        bound: &mut FxIndexMap<LocalId, ComptimeValue>,
    ) -> bool {
        let Some(&hir) = host.hirs.get(&file) else {
            return false;
        };
        match &hir.pats[pat_id] {
            Pat::Wildcard | Pat::Error => true,
            Pat::Ident(_) => {
                if let Some(&lid) = host
                    .resolved
                    .files
                    .get(&file)
                    .and_then(|rf| rf.pat_locals.get(&pat_id))
                {
                    bound.insert(lid, val.clone());
                }
                true
            }
            Pat::Literal(lit) => match (lit, val) {
                (Literal::Unit, ComptimeValue::Unit) => true,
                (Literal::Bool(a), ComptimeValue::Bool(b)) => a == b,
                (Literal::Int(a), ComptimeValue::Int(b)) => a == b,
                (Literal::Float(a), ComptimeValue::Float(b)) => a == b,
                (Literal::BigInt(a), ComptimeValue::BigInt(b)) => a == b,
                (Literal::String(a), ComptimeValue::String(b)) => a == b,
                _ => false,
            },
            Pat::Variant { tag, payload } => {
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
                    (Some(sub), Some(vp)) => self.match_pat(host, file, *sub, vp, bound),
                    (None, None) => true,
                    _ => false,
                }
            }
            Pat::Tuple(elems) => {
                let ComptimeValue::Tuple(vals) = val else {
                    return false;
                };
                if elems.len() != vals.len() {
                    return false;
                }
                elems
                    .iter()
                    .zip(vals)
                    .all(|(&p, v)| self.match_pat(host, file, p, v, bound))
            }
            Pat::Record { fields, .. } => {
                let ComptimeValue::Record(map) = val else {
                    return false;
                };
                fields.iter().all(|&(k, sub)| {
                    map.get(&k)
                        .is_some_and(|fv| self.match_pat(host, file, sub, fv, bound))
                })
            }
            Pat::Or(alts) => {
                for &alt in alts {
                    let mut attempt = bound.clone();
                    if self.match_pat(host, file, alt, val, &mut attempt) {
                        *bound = attempt;
                        return true;
                    }
                }
                false
            }
        }
    }
}

fn restore_bound_locals(
    locals: &mut FxIndexMap<LocalId, ComptimeValue>,
    saved: Vec<(LocalId, Option<ComptimeValue>)>,
) {
    for (lid, prev) in saved {
        match prev {
            Some(v) => {
                locals.insert(lid, v);
            }
            None => {
                locals.shift_remove(&lid);
            }
        }
    }
}

fn checked_int_result(host: &mut ComptimeHost<'_>, v: i128, span: Span) -> EvalFlow {
    if !(-MAX_SAFE_INT..=MAX_SAFE_INT).contains(&v) {
        host.diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0503,
                "comptime `Int` arithmetic overflowed IEEE 754 safe integer range",
            )
            .with_primary_label(span, "integer overflow"),
        );
        return EvalFlow::Error;
    }
    EvalFlow::Value(ComptimeValue::Int(v as i64))
}

const MAX_COMPTIME_BIGINT_BITS: u64 = 65_536;

fn bigint_binop(
    host: &mut ComptimeHost<'_>,
    a: String,
    b: String,
    is_mul: bool,
    f: impl FnOnce(BigInt, BigInt) -> BigInt,
    span: Span,
) -> EvalFlow {
    let (Ok(x), Ok(y)) = (BigInt::from_str(&a), BigInt::from_str(&b)) else {
        host.diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0503,
                "invalid `BigInt` operand in compile-time arithmetic",
            )
            .with_primary_label(span, "invalid `BigInt`"),
        );
        return EvalFlow::Error;
    };
    if is_mul && x.bits().saturating_add(y.bits()) > MAX_COMPTIME_BIGINT_BITS {
        host.diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0501,
                format!(
                    "comptime `BigInt` exceeded maximum compile-time bit length ({MAX_COMPTIME_BIGINT_BITS} bits)"
                ),
            )
            .with_primary_label(span, "comptime memory limit exceeded"),
        );
        return EvalFlow::Error;
    }
    let out = f(x, y);
    if out.bits() > MAX_COMPTIME_BIGINT_BITS {
        host.diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0501,
                format!(
                    "comptime `BigInt` exceeded maximum compile-time bit length ({MAX_COMPTIME_BIGINT_BITS} bits)"
                ),
            )
            .with_primary_label(span, "comptime memory limit exceeded"),
        );
        return EvalFlow::Error;
    }
    EvalFlow::Value(ComptimeValue::BigInt(out.to_string()))
}

fn bigint_cmp(
    host: &mut ComptimeHost<'_>,
    a: String,
    b: String,
    f: impl FnOnce(BigInt, BigInt) -> bool,
    span: Span,
) -> EvalFlow {
    let (Ok(x), Ok(y)) = (BigInt::from_str(&a), BigInt::from_str(&b)) else {
        host.diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0503,
                "invalid `BigInt` operand in compile-time comparison",
            )
            .with_primary_label(span, "invalid `BigInt`"),
        );
        return EvalFlow::Error;
    };
    EvalFlow::Value(ComptimeValue::Bool(f(x, y)))
}

fn expect_type_val(
    host: &mut ComptimeHost<'_>,
    val: Option<&ComptimeValue>,
    span: Span,
) -> Option<TyId> {
    match val {
        Some(ComptimeValue::TypeVal(ty)) => Some(*ty),
        _ => {
            host.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0510,
                    "type reflection function expects a compile-time `type` argument",
                )
                .with_primary_label(span, "expected compile-time `type`"),
            );
            None
        }
    }
}

/// Expand `TyKind::Alias` ONLY — NEVER expands `TyKind::Opaque` so opaque boundaries are 100% enforced!
fn expand_aliases_only(tys: &mut TyInterner, mut ty: TyId) -> TyId {
    for _ in 0..64 {
        if let TyKind::Alias { def_id, args } = tys.get(ty).clone()
            && let Some(info) = tys.alias_defs.get(&def_id).cloned()
        {
            ty = tys.substitute(info.target, &info.type_params, &args);
        } else {
            break;
        }
    }
    ty
}

/// Returns `Some(inner)` iff `ty` is `Option<inner>` = `[#Some(inner) | #None]` (closed).
fn extract_option_inner(
    tys: &TyInterner,
    interner: &yuzu_base::Interner,
    ty: TyId,
) -> Option<TyId> {
    let TyKind::Variant(row) = tys.get(ty) else {
        return None;
    };
    if row.tail != yuzu_ty::RowTail::Closed || row.cases.len() != 2 {
        return None;
    }
    let some = interner.lookup("Some")?;
    let none = interner.lookup("None")?;
    if !matches!(row.cases.get(&none), Some(None)) {
        return None;
    }
    match row.cases.get(&some) {
        Some(Some(inner)) => Some(*inner),
        _ => None,
    }
}

/// Look up a `pub fn <decl_name>` inside the defining module of an `opaque type` (or `extern type`).
fn resolve_decl_in_type_module(
    host: &mut ComptimeHost<'_>,
    target_ty: TyId,
    decl_name: &str,
    span: Span,
    emit_error: bool,
) -> Option<DefId> {
    let head = expand_aliases_only(host.tys, target_ty);
    let owner = match host.tys.get(head) {
        TyKind::Opaque { def_id, .. } => host.tys.opaque_defs.get(def_id).map(|i| i.owner),
        TyKind::Extern { def_id, .. } => host.resolved.defs.get(def_id.0 as usize).map(|d| d.owner),
        _ => None,
    };
    let Some(owner_scope) = owner else {
        if emit_error {
            let ty_str = host.tys.display(head, host.interner);
            host.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0511,
                    format!(
                        "`Type::callDecl` cannot look up `{decl_name}` on non-nominal type `{ty_str}`"
                    ),
                )
                .with_primary_label(span, "no defining module for type"),
            );
        }
        return None;
    };

    let decl_sym = host.interner.lookup(decl_name);
    let member = decl_sym.and_then(|sym| {
        host.resolved
            .mod_members
            .get(&owner_scope)
            .and_then(|members| members.get(&sym))
            .copied()
    });

    match member {
        Some(m)
            if m.visibility == Visibility::Public
                && matches!(m.kind, DefKind::Fn | DefKind::ExternFn)
                && (host.transparent_scopes.contains(&owner_scope)
                    || host.resolved.public_defs.contains(&m.def_id)) =>
        {
            Some(m.def_id)
        }
        Some(m) if emit_error => {
            host.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0511,
                    format!(
                        "declaration `{decl_name}` on target type is private or not publicly accessible"
                    ),
                )
                .with_primary_label(
                    span,
                    "cannot invoke non-public declaration via `Type::callDecl`",
                )
                .with_secondary_label(m.span, "defined here"),
            );
            None
        }
        None if emit_error => {
            let ty_str = host.tys.display(head, host.interner);
            host.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0511,
                    format!(
                        "declaration `pub fn {decl_name}` not found in defining module of `{ty_str}`"
                    ),
                )
                .with_primary_label(span, "missing declaration"),
            );
            None
        }
        _ => None,
    }
}
