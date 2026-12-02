//! Bidirectional expression checking/synthesis, match row narrowing, binary operators, calls, and statements.

use yuzu_base::{FxIndexSet, Span, Symbol, fx_index_map, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::*;
use yuzu_resolve::{DefKind, Res, StdBuiltinFn};

use crate::abi::FnRuntimeAbi;
use crate::comptime_api::ComptimeValue;
use crate::tir::*;
use crate::ty::{
    EffectAbi, EffectRow, EffectTail, RecordRow, RowKind, RowTail, TyId, TyKind, VariantRow,
};
use crate::unify::UnifyCtx;

use super::{AmbientEffects, BodyCtx, Checker};

impl Checker<'_> {
    pub(crate) fn check_expr(&mut self, expr_id: ExprId, expected: TyId) -> TirExpr {
        let span = self.hir.source_map.expr_span(expr_id);
        let expected_norm = self.unify.resolve(&self.state.tys, expected);
        let expected_head = self.expand_head(expected_norm);

        match &self.hir.exprs[expr_id] {
            Expr::Block { stmts, tail } => {
                return self.check_block_expr(stmts, *tail, Some(expected_norm), span);
            }
            Expr::If {
                is_comptime,
                cond,
                then_branch,
                else_branch,
            } => {
                return self.check_if_expr(
                    *is_comptime,
                    *cond,
                    *then_branch,
                    *else_branch,
                    Some(expected_norm),
                    span,
                );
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
                    decl_eff_items.as_deref(),
                    *body,
                    Some(target_ret),
                    span,
                );
                let exp_abi_before = self.unify.effect_row_abi(&exp_effects);
                let ctx = UnifyCtx {
                    interner: self.interner,
                    transparent_scopes: &self.body.transparent_scopes,
                    param_lacks: &self.body.current_param_lacks,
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
                self.unify.enter_effect_join(&self.state.tys, &[exp_elem]);
                let mut tir_elems = Vec::with_capacity(elems.len());
                let mut elem_abis = Vec::with_capacity(elems.len());
                for &e in elems {
                    let elem = self.check_expr(e, exp_elem);
                    let abi = self.expr_runtime_abi(&elem);
                    tir_elems.push(elem);
                    elem_abis.push(abi);
                }
                self.unify.exit_effect_join();
                if let Some(target_rabi) = self.fn_abi_from_ty(exp_elem) {
                    for (elem, actual_opt) in tir_elems.iter_mut().zip(elem_abis) {
                        let ehead = self.expand_head(elem.ty);
                        if !matches!(self.state.tys.get(ehead), TyKind::Never)
                            && let Some(actual) = actual_opt
                        {
                            let prev = std::mem::replace(
                                elem,
                                TirExpr {
                                    ty: self.state.tys.error,
                                    span,
                                    kind: TirExprKind::Error,
                                },
                            );
                            *elem = self.adapt_fn_expr_from_abi(prev, &actual, &target_rabi);
                            elem.ty = exp_elem;
                        }
                    }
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
            // Re-expand `expected_norm` after `synth_expr` so inference vars linked to a function
            // type during subexpression checking still trigger `adapt_fn_expr`.
            let expected_head_now = self.expand_head(expected_norm);
            let expected_was_fn =
                matches!(self.state.tys.get(expected_head_now), TyKind::Fn { .. });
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

    pub(super) fn check_match(
        &mut self,
        scrutinee_id: ExprId,
        arms: &[MatchArm],
        expected: Option<TyId>,
        span: Span,
    ) -> TirExpr {
        let scrutinee = self.synth_expr(scrutinee_id);
        let scrutinee_ty = self.unify.normalize(&mut self.state.tys, scrutinee.ty);
        let join_ty = expected.unwrap_or_else(|| self.unify.fresh_var(&mut self.state.tys));
        self.unify.enter_effect_join(&self.state.tys, &[join_ty]);
        let mut any_non_never = false;

        let mut handled_tags: FxIndexSet<Symbol> = fx_index_set();
        let mut tir_arms = Vec::with_capacity(arms.len());
        let mut arm_abis = Vec::with_capacity(arms.len());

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
            let tir_body = self.check_expr(arm.body, join_ty);
            let arm_abi = self.expr_runtime_abi(&tir_body);
            let body_head = self.expand_head(tir_body.ty);
            if !matches!(self.state.tys.get(body_head), TyKind::Never) {
                any_non_never = true;
            }

            tir_arms.push(TirMatchArm {
                pat: tir_pat,
                guard: tir_guard,
                body: tir_body,
                span: arm_span,
            });
            arm_abis.push(arm_abi);
        }
        self.unify.exit_effect_join();
        if any_non_never && let Some(target_rabi) = self.fn_abi_from_ty(join_ty) {
            for (arm, actual_opt) in tir_arms.iter_mut().zip(arm_abis) {
                let bhead = self.expand_head(arm.body.ty);
                if !matches!(self.state.tys.get(bhead), TyKind::Never)
                    && let Some(actual) = actual_opt
                {
                    let prev = std::mem::replace(
                        &mut arm.body,
                        TirExpr {
                            ty: self.state.tys.error,
                            span: arm.span,
                            kind: TirExprKind::Error,
                        },
                    );
                    arm.body = self.adapt_fn_expr_from_abi(prev, &actual, &target_rabi);
                    arm.body.ty = join_ty;
                }
            }
        }

        let final_scrut_ty = self.unify.normalize(&mut self.state.tys, scrutinee_ty);
        let raw_res_ty = if any_non_never || expected.is_some() {
            join_ty
        } else if arms.is_empty() {
            self.state.tys.unit
        } else {
            self.state.tys.never
        };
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

    pub(super) fn compute_row_narrowed_ty(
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
                        if let Some(cv) = self.body.comptime_env.locals.get(&lid).cloned() {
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
                self.unify.enter_effect_join(&self.state.tys, &[elem_ty]);
                let mut tir_elems = Vec::with_capacity(elems.len());
                let mut elem_abis = Vec::with_capacity(elems.len());
                for &e in elems {
                    let elem = self.check_expr(e, elem_ty);
                    let abi = self.expr_runtime_abi(&elem);
                    tir_elems.push(elem);
                    elem_abis.push(abi);
                }
                self.unify.exit_effect_join();
                let resolved_elem = self.unify.normalize(&mut self.state.tys, elem_ty);
                if let Some(target_rabi) = self.fn_abi_from_ty(resolved_elem) {
                    for (elem, actual_opt) in tir_elems.iter_mut().zip(elem_abis) {
                        let ehead = self.expand_head(elem.ty);
                        if !matches!(self.state.tys.get(ehead), TyKind::Never)
                            && let Some(actual) = actual_opt
                        {
                            let prev = std::mem::replace(
                                elem,
                                TirExpr {
                                    ty: self.state.tys.error,
                                    span,
                                    kind: TirExprKind::Error,
                                },
                            );
                            *elem = self.adapt_fn_expr_from_abi(prev, &actual, &target_rabi);
                            elem.ty = resolved_elem;
                        }
                    }
                }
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
                                    .body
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
                    && let Some(meta) = self.body.comptime_env.locals.get(&lid).cloned()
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
                        if !self.body.ambient.is_async_ctx {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0420,
                                    "`await` can only be used inside an `async` function, `async` closure, or top-level statement",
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
                            if !type_args.is_empty() {
                                self.check_type_arg_count(
                                    type_args,
                                    Self::std_builtin_display_name(b),
                                    0,
                                    span,
                                );
                            }
                            return self.synth_comptime_builtin_call(expr_id, b, args, span);
                        }
                        Some(Res::Def(DefKind::Fn, def_id))
                            if self.state.comptime_fns.contains(&def_id) =>
                        {
                            if self.body.in_comptime_fn_def {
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

                // Directly instantiate generic `fn` / `extern fn` / polymorphic `StdFn` calls with explicit `type_args`
                let callee_expr = if matches!(self.hir.exprs[*callee], Expr::Path(_)) {
                    match self.rf.expr_res.get(callee).copied() {
                        Some(Res::Def(DefKind::Fn | DefKind::ExternFn, def_id)) => {
                            let cspan = self.hir.source_map.expr_span(*callee);
                            let ty = self.instantiate_fn(def_id, Some((expr_id, type_args)), span);
                            TirExpr {
                                ty,
                                span: cspan,
                                kind: TirExprKind::DefRef(def_id),
                            }
                        }
                        Some(Res::StdFn(builtin)) => {
                            let cspan = self.hir.source_map.expr_span(*callee);
                            let ty = self.instantiate_std_builtin(builtin, type_args, span);
                            if matches!(
                                builtin,
                                StdBuiltinFn::DictEmpty
                                    | StdBuiltinFn::DictGet
                                    | StdBuiltinFn::DictSet
                            ) {
                                self.record_dict_key_check_from_builtin(builtin, ty, span);
                            }
                            TirExpr {
                                ty,
                                span: cspan,
                                kind: TirExprKind::StdBuiltin(builtin),
                            }
                        }
                        _ => {
                            if !type_args.is_empty() {
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0301,
                                        "cannot supply type arguments to non-generic callee",
                                    )
                                    .with_primary_label(span, "unexpected type arguments"),
                                );
                            }
                            self.synth_expr(*callee)
                        }
                    }
                } else {
                    if !type_args.is_empty() {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0301,
                                "cannot supply type arguments to non-generic callee",
                            )
                            .with_primary_label(span, "unexpected type arguments"),
                        );
                    }
                    self.synth_expr(*callee)
                };

                self.finish_call_expr(callee_expr, args, span)
            }
            Expr::Block { stmts, tail } => self.check_block_expr(stmts, *tail, None, span),
            Expr::If {
                is_comptime,
                cond,
                then_branch,
                else_branch,
            } => self.check_if_expr(*is_comptime, *cond, *then_branch, *else_branch, None, span),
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
                let (tir_body, actual_effects) = self.check_closure_body(
                    *is_async,
                    decl_eff_items.as_deref(),
                    *body,
                    expected_ret,
                    span,
                );
                let norm_eff = self.normalize_and_validate_effect_row(&actual_effects, span);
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
                self.body.ambient.ask_capture_vars.push(super::AskCapture {
                    rv,
                    span,
                    from_perform_ask: true,
                });
                self.body.ambient.performed_ask_span.get_or_insert(span);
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

    fn check_block_expr(
        &mut self,
        stmts: &[StmtId],
        tail: Option<ExprId>,
        expected: Option<TyId>,
        span: Span,
    ) -> TirExpr {
        let mut tir_stmts = Vec::with_capacity(stmts.len());
        let mut diverges = false;
        for &stmt_id in stmts {
            let s = self.check_stmt(stmt_id);
            let stmt_diverges = match &s {
                TirStmt::Return(_) | TirStmt::Break | TirStmt::Continue => true,
                TirStmt::Expr(e) => {
                    let norm = self.unify.normalize(&mut self.state.tys, e.ty);
                    matches!(self.state.tys.get(norm), TyKind::Never)
                }
                _ => false,
            };
            if stmt_diverges {
                diverges = true;
            }
            tir_stmts.push(s);
        }
        let (tir_tail, block_ty) = if let Some(t) = tail {
            let te = match expected {
                Some(exp) => self.check_expr(t, exp),
                None => self.synth_expr(t),
            };
            let ty = te.ty;
            (Some(Box::new(te)), ty)
        } else if diverges {
            (None, self.state.tys.never)
        } else {
            if let Some(exp) = expected {
                self.unify(exp, self.state.tys.unit, span);
            }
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

    fn check_if_expr(
        &mut self,
        is_comptime: bool,
        cond: ExprId,
        then_branch: ExprId,
        else_branch: Option<ExprId>,
        expected: Option<TyId>,
        span: Span,
    ) -> TirExpr {
        if is_comptime {
            return self.check_comptime_if(cond, then_branch, else_branch, expected, span);
        }
        let tir_cond = self.check_expr(cond, self.state.tys.bool);
        let Some(else_id) = else_branch else {
            let tir_then = self.check_expr(then_branch, self.state.tys.unit);
            if let Some(exp) = expected {
                self.unify(exp, self.state.tys.unit, span);
            }
            return TirExpr {
                ty: self.state.tys.unit,
                span,
                kind: TirExprKind::If {
                    cond: Box::new(tir_cond),
                    then_branch: Box::new(tir_then),
                    else_branch: None,
                },
            };
        };

        let join_ty = expected.unwrap_or_else(|| self.unify.fresh_var(&mut self.state.tys));
        self.unify.enter_effect_join(&self.state.tys, &[join_ty]);
        let mut tir_then = self.check_expr(then_branch, join_ty);
        let then_abi = self.expr_runtime_abi(&tir_then);
        let mut tir_else = self.check_expr(else_id, join_ty);
        let else_abi = self.expr_runtime_abi(&tir_else);
        self.unify.exit_effect_join();

        let then_head = self.expand_head(tir_then.ty);
        let then_never = matches!(self.state.tys.get(then_head), TyKind::Never);
        let else_head = self.expand_head(tir_else.ty);
        let else_never = matches!(self.state.tys.get(else_head), TyKind::Never);
        let any_non_never = !then_never || !else_never;
        if any_non_never && let Some(target_rabi) = self.fn_abi_from_ty(join_ty) {
            if !then_never && let Some(actual) = then_abi {
                tir_then = self.adapt_fn_expr_from_abi(tir_then, &actual, &target_rabi);
                tir_then.ty = join_ty;
            }
            if !else_never && let Some(actual) = else_abi {
                tir_else = self.adapt_fn_expr_from_abi(tir_else, &actual, &target_rabi);
                tir_else.ty = join_ty;
            }
        }
        let ty = if any_non_never || expected.is_some() {
            self.unify.normalize(&mut self.state.tys, join_ty)
        } else {
            self.state.tys.never
        };
        TirExpr {
            ty,
            span,
            kind: TirExprKind::If {
                cond: Box::new(tir_cond),
                then_branch: Box::new(tir_then),
                else_branch: Some(Box::new(tir_else)),
            },
        }
    }

    pub(super) fn check_closure_body(
        &mut self,
        is_async: bool,
        decl_eff_items: Option<&[EffectItem]>,
        body_id: ExprId,
        expected_ret: Option<TyId>,
        span: Span,
    ) -> (TirExpr, EffectRow) {
        let has_explicit_eff = decl_eff_items.is_some();
        let decl_effects = if let Some(items) = decl_eff_items {
            self.lower_effects(items, span)
        } else {
            EffectRow::pure()
        };

        let mut closure_init_ambient = AmbientEffects::new(
            is_async,
            has_explicit_eff && decl_effects.abi() == EffectAbi::WithCtx,
        );
        if has_explicit_eff && let Some(ask_row) = &decl_effects.ask {
            closure_init_ambient.known_ask_fields = self.unify.normalize_record_row(ask_row).fields;
        } else if !has_explicit_eff {
            closure_init_ambient.known_ask_fields = self.body.ambient.known_ask_fields.clone();
        }
        let prev_ret = self.body.current_ret_ty;
        let prev_loop = std::mem::replace(&mut self.body.loop_depth, 0);
        let (tir_body, closure_ambient) = self.with_ambient(closure_init_ambient, |this| {
            let tb = this.with_effect_barrier(span, |this| {
                if let Some(r_ty) = expected_ret {
                    this.body.current_ret_ty = Some(r_ty);
                    this.check_expr(body_id, r_ty)
                } else {
                    let inferred_ret = this.unify.fresh_var(&mut this.state.tys);
                    this.body.current_ret_ty = Some(inferred_ret);
                    let mut tb = this.synth_expr(body_id);
                    let body_head = this.expand_head(tb.ty);
                    if !matches!(this.state.tys.get(body_head), TyKind::Never) {
                        this.unify(inferred_ret, tb.ty, tb.span);
                        let resolved_ret = this.unify.resolve(&this.state.tys, inferred_ret);
                        if let Some(target_rabi) = this.fn_abi_from_ty(resolved_ret) {
                            tb = this.adapt_fn_expr(tb, &target_rabi);
                        }
                        tb.ty = resolved_ret;
                    } else {
                        let resolved_ret = this.unify.resolve(&this.state.tys, inferred_ret);
                        if !matches!(this.state.tys.get(resolved_ret), TyKind::Infer(_)) {
                            tb.ty = resolved_ret;
                        }
                    }
                    tb
                }
            });
            let _ = this.flush_ask_captures(true);
            this.flush_throw_captures(has_explicit_eff);
            tb
        });
        self.body.loop_depth = prev_loop;
        self.body.current_ret_ty = prev_ret;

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
            for &(oty, tspan) in &closure_ambient.throw_opaque_tys {
                let ty_str = self.state.tys.display(oty, self.interner);
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0402,
                        format!(
                            "cannot propagate opaque `Task` error type `{ty_str}` outside its defining module in closure"
                        ),
                    )
                    .with_primary_label(tspan, "opaque `Task` error awaited here")
                    .with_note("handle opaque `Task` errors with catch-all `try ... catch _ { _ => ... }`"),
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
                let resolved =
                    self.normalize_and_validate_effect_row(&EffectRow::new(None, None, pt), pspan);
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
                let guaranteed = self.body.current_param_lacks.get(&tp);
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
                let guaranteed = self.body.current_param_lacks.get(&tp);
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

    pub(super) fn synth_binary(
        &mut self,
        op: BinaryOp,
        lhs_id: ExprId,
        rhs_id: ExprId,
        span: Span,
    ) -> TirExpr {
        let lhs = self.synth_expr(lhs_id);
        let rhs = self.synth_expr(rhs_id);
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
                self.unify(lty, rty, span);
                let norm = self.expand_head(lty);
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

    pub(super) fn check_stmt(&mut self, stmt_id: StmtId) -> TirStmt {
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
                        self.body
                            .comptime_env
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
                        self.body.comptime_env.locals.insert(*lid, cv);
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
                let mut const_ctx = BodyCtx::new(self.body.transparent_scopes.clone());
                const_ctx.current_param_lacks = self.body.current_param_lacks.clone();
                const_ctx.comptime_env = self.body.comptime_env.clone();
                const_ctx.in_comptime_fn_def = self.body.in_comptime_fn_def;
                let (val, inner_ctx) = self.with_body_ctx(const_ctx, |this| {
                    let v = this.check_expr(c.value, exp);
                    let _ = this.flush_ask_captures(true);
                    this.flush_throw_captures(true);
                    this.flush_dict_key_checks();
                    v
                });
                let cname = c
                    .name
                    .map_or("<missing>", |n| self.interner.resolve(n))
                    .to_owned();
                self.verify_fn_effects(
                    &inner_ctx.ambient,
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
                    if !self.body.in_comptime_fn_def
                        && self.state.diagnostics.len() == diag_before
                        && let Some(cv) = self.try_eval_comptime_tir_silent(&val, const_span)
                    {
                        self.body.comptime_env.locals.insert(lid, cv);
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
                let tir_body = self.with_loop(|this| this.check_expr(*body, this.state.tys.unit));
                TirStmt::For {
                    pat: tir_pat,
                    iter: tir_iter,
                    body: tir_body,
                }
            }
            Stmt::While { cond, body } => {
                let tir_cond = self.check_expr(*cond, self.state.tys.bool);
                let tir_body = self.with_loop(|this| this.check_expr(*body, this.state.tys.unit));
                TirStmt::While {
                    cond: tir_cond,
                    body: tir_body,
                }
            }
            Stmt::Return(expr) => {
                let span = self.hir.source_map.stmt_span(stmt_id);
                let Some(ret_exp) = self.body.current_ret_ty else {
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
                if self.body.loop_depth == 0 {
                    let span = self.hir.source_map.stmt_span(stmt_id);
                    self.state.diagnostics.push(
                        Diagnostic::error(ErrorCode::E0300, "`break` used outside of a loop")
                            .with_primary_label(span, "outside loop"),
                    );
                }
                TirStmt::Break
            }
            Stmt::Continue => {
                if self.body.loop_depth == 0 {
                    let span = self.hir.source_map.stmt_span(stmt_id);
                    self.state.diagnostics.push(
                        Diagnostic::error(ErrorCode::E0300, "`continue` used outside of a loop")
                            .with_primary_label(span, "outside loop"),
                    );
                }
                TirStmt::Continue
            }
            Stmt::Expr(e) => TirStmt::Expr(self.synth_expr(*e)),
        }
    }

    pub(super) fn finish_call_expr(
        &mut self,
        callee_expr: TirExpr,
        args: &[ExprId],
        span: Span,
    ) -> TirExpr {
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
                let mut arg_abis = Vec::with_capacity(args.len());
                self.unify.enter_effect_join(&self.state.tys, &params);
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
                            arg_abis.push(None);
                        } else {
                            let abi = self.expr_runtime_abi(&arg_expr);
                            arg_abis.push(abi);
                        }
                        tir_args.push(arg_expr);
                    } else {
                        tir_args.push(self.synth_expr(arg_id));
                        arg_abis.push(None);
                    }
                }
                self.unify.exit_effect_join();

                // Adapt generic-parameter (`param_abis[idx] == None`) function arguments whose joined
                // effect ABI upgraded after sibling arguments were checked.
                for (idx, (arg_expr, actual_opt)) in tir_args.iter_mut().zip(arg_abis).enumerate() {
                    if let Some(actual) = actual_opt
                        && let Some(&exp_ty) = params.get(idx)
                        && let Some(target_rabi) = self.fn_abi_from_ty(exp_ty)
                    {
                        let ahead = self.expand_head(arg_expr.ty);
                        if !matches!(self.state.tys.get(ahead), TyKind::Never) {
                            let prev = std::mem::replace(
                                arg_expr,
                                TirExpr {
                                    ty: self.state.tys.error,
                                    span,
                                    kind: TirExprKind::Error,
                                },
                            );
                            *arg_expr = self.adapt_fn_expr_from_abi(prev, &actual, &target_rabi);
                            arg_expr.ty = self.unify.normalize(&mut self.state.tys, exp_ty);
                        }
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
}
