//! Compile-time evaluation bridge, value materialization, `comptime if`/`for`, and local remapping.

use yuzu_base::{FxIndexMap, Span, fx_index_map};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::*;
use yuzu_resolve::{DefId, LocalId, Res, StdBuiltinFn};

use crate::comptime_api::{ComptimeHost, ComptimeValue};
use crate::reflect::{eval_type_fields, eval_type_inner, eval_type_variants};
use crate::tir::*;
use crate::ty::{EffectRow, RecordRow, RowTail, TyId, TyKind, VariantRow};

use super::{BodyCtx, Checker};

impl Checker<'_> {
    pub(super) fn is_shorthand_record_candidate(&self, expr_id: ExprId) -> bool {
        self.body.structural_body_expr != Some(expr_id)
            && matches!(
                &self.hir.exprs[expr_id],
                Expr::Block {
                    stmts,
                    tail: Some(t),
                } if stmts.is_empty()
                    && matches!(&self.hir.exprs[*t], Expr::Path(segs) if segs.len() == 1)
            )
    }

    pub(super) fn eval_comptime_tir(
        &mut self,
        expr: &TirExpr,
        call_span: Span,
    ) -> Option<ComptimeValue> {
        self.ensure_tir_deps_checked(expr);
        let env = self.body.comptime_env.clone();
        self.with_comptime(|comptime, host| comptime.eval_tir(host, expr, &env, call_span))
    }

    pub(super) fn try_eval_comptime_tir_silent(
        &mut self,
        expr: &TirExpr,
        call_span: Span,
    ) -> Option<ComptimeValue> {
        self.ensure_tir_deps_checked(expr);
        let mut scratch_diags = Vec::new();
        let mut host = ComptimeHost {
            tir_fns: &self.state.ctfe_fns,
            tir_consts: &self.state.ctfe_consts,
            def_tys: &self.state.def_tys,
            resolved: self.resolved,
            tys: &mut self.state.tys,
            interner: self.interner,
            transparent_scopes: &self.body.transparent_scopes,
            diagnostics: &mut scratch_diags,
        };
        let val = self.comptime.eval_tir_speculative(
            &mut host,
            expr,
            &self.body.comptime_env,
            call_span,
        )?;
        scratch_diags.is_empty().then_some(val)
    }

    pub(super) fn try_eval_comptime_type_val(&mut self, expr_id: ExprId) -> Option<TyId> {
        match &self.hir.exprs[expr_id] {
            Expr::Path(_) => match self.rf.expr_res.get(&expr_id).copied() {
                Some(Res::TypeParam(tp_id)) => {
                    self.body.comptime_env.type_params.get(&tp_id).copied()
                }
                Some(Res::Local(lid)) => match self.body.comptime_env.locals.get(&lid) {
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
                match (self.body.comptime_env.locals.get(&lid), fname) {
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
                    let Some(inner_target) = self.eval_comptime_type_arg(arg0, span) else {
                        return Some(self.state.tys.error);
                    };
                    Some(
                        eval_type_inner(
                            &mut self.state.tys,
                            self.interner,
                            inner_target,
                            span,
                            &mut self.state.diagnostics,
                        )
                        .unwrap_or(self.state.tys.error),
                    )
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub(super) fn comptime_value_ty(&mut self, val: &ComptimeValue) -> TyId {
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
            ComptimeValue::TypeVal(_)
            | ComptimeValue::FieldMeta { .. }
            | ComptimeValue::VariantMeta { .. } => self.state.tys.error,
        }
    }

    /// Expand `Alias` and `Opaque` wrappers to validate the runtime representation shape of a
    /// materialized [`ComptimeValue`] while preserving the outer nominal `ty` on the emitted TIR.
    pub(super) fn unwrap_ty_for_ctfe(&mut self, mut ty: TyId) -> TyId {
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

    pub(super) fn ctfe_value_mismatch_tir(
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
    pub(super) fn comptime_value_to_tir(
        &mut self,
        val: ComptimeValue,
        ty: TyId,
        span: Span,
    ) -> TirExpr {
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

    /// Validate and evaluate a compile-time `type` expression (type parameter, type local,
    /// `f.ty` / `v.payloadTy`, `Type::inner(...)`, or `comptime if`) directly to a concrete [`TyId`].
    pub(super) fn eval_comptime_type_arg(
        &mut self,
        expr_id: ExprId,
        call_span: Span,
    ) -> Option<TyId> {
        let expr_span = self.hir.source_map.expr_span(expr_id);
        match &self.hir.exprs[expr_id] {
            Expr::Path(_) => match self.rf.expr_res.get(&expr_id).copied() {
                Some(Res::TypeParam(tp_id)) => {
                    if let Some(&ty) = self.body.comptime_env.type_params.get(&tp_id) {
                        Some(ty)
                    } else {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0503,
                                "unresolved `comptime` type parameter",
                            )
                            .with_primary_label(
                                expr_span,
                                "type parameter has no concrete type here",
                            ),
                        );
                        None
                    }
                }
                Some(Res::Local(lid)) => match self.body.comptime_env.locals.get(&lid) {
                    Some(ComptimeValue::TypeVal(ty)) => Some(*ty),
                    _ => {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0510,
                                "expected compile-time `type` value",
                            )
                            .with_primary_label(expr_span, "expected compile-time `type`"),
                        );
                        None
                    }
                },
                _ => {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0510,
                            "expected compile-time `type` argument (type parameter, type local, or `Type::inner(...)`)",
                        )
                        .with_primary_label(expr_span, "expected compile-time `type`"),
                    );
                    None
                }
            },
            Expr::Field { base, field } => {
                if matches!(self.hir.exprs[*base], Expr::Path(_))
                    && let Some(&Res::Local(lid)) = self.rf.expr_res.get(base)
                {
                    let fname = self.interner.resolve(*field);
                    match (self.body.comptime_env.locals.get(&lid), fname) {
                        (Some(ComptimeValue::FieldMeta { ty, .. }), "ty") => Some(*ty),
                        (
                            Some(ComptimeValue::VariantMeta {
                                payload_ty: Some(ty),
                                ..
                            }),
                            "payloadTy",
                        ) => Some(*ty),
                        (
                            Some(ComptimeValue::VariantMeta {
                                tag,
                                payload_ty: None,
                                ..
                            }),
                            "payloadTy",
                        ) => {
                            let tag = tag.clone();
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0510,
                                    format!("variant `#{tag}` has no payload type"),
                                )
                                .with_primary_label(expr_span, "no payload on variant"),
                            );
                            None
                        }
                        _ => {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0510,
                                    "expected compile-time `type` metadata field (`f.ty` or `v.payloadTy`)",
                                )
                                .with_primary_label(expr_span, "expected compile-time `type`"),
                            );
                            None
                        }
                    }
                } else {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0510,
                            "expected compile-time `type` metadata field (`f.ty` or `v.payloadTy`)",
                        )
                        .with_primary_label(expr_span, "expected compile-time `type`"),
                    );
                    None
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
                        return None;
                    }
                    let inner_arg = args[0];
                    let target = self.eval_comptime_type_arg(inner_arg, call_span)?;
                    eval_type_inner(
                        &mut self.state.tys,
                        self.interner,
                        target,
                        expr_span,
                        &mut self.state.diagnostics,
                    )
                } else {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0510,
                            "expected compile-time `type` argument (type parameter, `f.ty`, `v.payloadTy`, or `Type::inner(...)`)",
                        )
                        .with_primary_label(expr_span, "expected compile-time `type`"),
                    );
                    None
                }
            }
            Expr::Block {
                stmts,
                tail: Some(t),
            } if stmts.is_empty() => {
                let t = *t;
                self.eval_comptime_type_arg(t, call_span)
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
                let take_then = self.eval_typed_comptime_bool(cond_id, call_span)?;
                if take_then {
                    self.eval_comptime_type_arg(then_id, call_span)
                } else if let Some(eb) = else_id {
                    self.eval_comptime_type_arg(eb, call_span)
                } else {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0510,
                            "`comptime if` in type-argument position requires an `else` branch",
                        )
                        .with_primary_label(expr_span, "missing `else` branch"),
                    );
                    None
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
                None
            }
        }
    }

    /// Statically typecheck a compile-time expression against `expected` in an isolated pure
    /// context (without eagerly invoking CTFE `comptime fn`s or polluting enclosing ambient effects).
    /// Returns `Some(tir)` if zero new diagnostics were emitted, or `None` if static checking failed.
    pub(super) fn check_pure_comptime_expr(
        &mut self,
        expr_id: ExprId,
        expected: TyId,
        context: &str,
    ) -> Option<TirExpr> {
        let expr_span = self.hir.source_map.expr_span(expr_id);
        let diag_before = self.state.diagnostics.len();
        let mut pure_ctx = BodyCtx::new(self.body.transparent_scopes.clone());
        pure_ctx.current_param_lacks = self.body.current_param_lacks.clone();
        pure_ctx.comptime_env = self.body.comptime_env.clone();
        pure_ctx.in_comptime_fn_def = true;
        let (tir, inner_ctx) = self.with_body_ctx(pure_ctx, |this| {
            let tir = this.check_expr(expr_id, expected);
            let _ = this.flush_ask_captures(true);
            this.flush_throw_captures(true);
            this.flush_dict_key_checks();
            tir
        });
        self.verify_fn_effects(
            &inner_ctx.ambient,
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
    pub(super) fn eval_typed_comptime_bool(
        &mut self,
        expr_id: ExprId,
        call_span: Span,
    ) -> Option<bool> {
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
                let val = self.eval_comptime_tir(&tir_cond, call_span)?;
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

    pub(super) fn check_comptime_if(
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
            self.with_structural_body(Some(then_branch), |this| match expected {
                Some(exp) => this.check_expr(then_branch, exp),
                None => this.synth_expr(then_branch),
            })
        } else if let Some(else_id) = else_branch {
            self.with_structural_body(Some(else_id), |this| match expected {
                Some(exp) => this.check_expr(else_id, exp),
                None => this.synth_expr(else_id),
            })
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
    pub(super) fn try_eval_comptime_meta_iter(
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
                let builtin = match self.rf.expr_res.get(callee) {
                    Some(Res::StdFn(b)) => *b,
                    _ => return Some(None),
                };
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
                let Some(target_ty) = self.eval_comptime_type_arg(arg0, call_span) else {
                    return Some(None);
                };
                let elems = match builtin {
                    StdBuiltinFn::TypeFields => eval_type_fields(
                        &mut self.state.tys,
                        self.interner,
                        target_ty,
                        expr_span,
                        &mut self.state.diagnostics,
                    ),
                    StdBuiltinFn::TypeVariants => eval_type_variants(
                        &mut self.state.tys,
                        self.interner,
                        target_ty,
                        expr_span,
                        &mut self.state.diagnostics,
                    ),
                    _ => None,
                };
                Some(elems)
            }
            _ => None,
        }
    }

    pub(super) fn check_comptime_for(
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
                let Some(tir_iter) =
                    self.check_pure_comptime_expr(iter, expected_arr, "`comptime for` iterable")
                else {
                    return TirStmt::Expr(TirExpr {
                        ty: self.state.tys.unit,
                        span,
                        kind: TirExprKind::Error,
                    });
                };
                let static_elem_ty = self.unify.normalize(&mut self.state.tys, elem_var);

                let Some(val) = self.eval_comptime_tir(&tir_iter, span) else {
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
            let fuel_ok =
                self.with_comptime(|comptime, host| comptime.consume_fuel_step(host, span));
            if !fuel_ok {
                break;
            }
            let prev_locals = self.body.comptime_env.locals.clone();
            let prev_local_tys = self.local_tys.clone();
            let prev_local_fn_abis = self.local_fn_abis.clone();
            let synth_start = self.spec.next_synth_local;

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
                        self.body.comptime_env.locals.insert(lid, elem);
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
            let prev_sb = self.body.structural_body_expr.replace(body);
            let mut iter_body = self.check_expr(body, self.state.tys.unit);
            self.body.structural_body_expr = prev_sb;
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
            self.body.comptime_env.locals = prev_locals;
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

    pub(super) fn eval_comptime_fn_call(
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
            if let Some(v) = self.eval_comptime_tir(&arg_expr, arg_expr.span) {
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

        self.ensure_def_tir_checked(def_id);

        let eval_res = self.with_comptime(|comptime, host| {
            comptime.eval_comptime_fn(host, def_id, &arg_vals, span)
        });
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

    /// Assign fresh disjoint `LocalId`s to all locals introduced within an unrolled `comptime for`
    /// iteration or specialized `fn<comptime T: type>` body so JS hygiene and `local_tys` never collide.
    pub(super) fn remap_unrolled_tir_locals(
        &mut self,
        expr: &mut TirExpr,
        initial: Option<&FxIndexMap<LocalId, LocalId>>,
    ) {
        let mut map = initial.cloned().unwrap_or_else(fx_index_map);
        self.remap_expr_locals(expr, &mut map);
    }

    pub(super) fn alloc_remapped_local(
        &mut self,
        orig: LocalId,
        map: &mut FxIndexMap<LocalId, LocalId>,
    ) -> LocalId {
        if let Some(&existing) = map.get(&orig) {
            return existing;
        }
        let fresh = LocalId(self.spec.next_synth_local);
        self.spec.next_synth_local += 1;
        if let Some(&ty) = self.local_tys.get(&orig) {
            self.local_tys.insert(fresh, ty);
        }
        map.insert(orig, fresh);
        fresh
    }

    pub(super) fn remap_pat_locals(
        &mut self,
        pat: &mut TirPat,
        map: &mut FxIndexMap<LocalId, LocalId>,
    ) {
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

    pub(super) fn remap_expr_locals(
        &mut self,
        expr: &mut TirExpr,
        map: &mut FxIndexMap<LocalId, LocalId>,
    ) {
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

    pub(super) fn remap_stmt_locals(
        &mut self,
        stmt: &mut TirStmt,
        map: &mut FxIndexMap<LocalId, LocalId>,
    ) {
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
