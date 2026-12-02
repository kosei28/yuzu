//! Runtime Effect ABI calculation, higher-order adapter synthesis (`EffectAdapt`),
//! uncommitted effect-variable pinning, and `async` `Task` error row projection.

use yuzu_base::{FxIndexMap, FxIndexSet, Span, Symbol, fx_index_map, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_resolve::TypeParamId;

use crate::infer::Checker;
use crate::tir::{FnParamAdapt, FnReturnAdapt, TirExpr, TirExprKind};
use crate::ty::{EffectAbi, EffectRow, EffectTail, RowKind, RowTail, TyId, TyKind, VariantRow};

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
    /// Row params that had conflicting kind usage (`Record` vs `Variant`/`Effect`) in the signature.
    pub(crate) error_row_params: FxIndexSet<TypeParamId>,
    pub(crate) runtime_abi: FnRuntimeAbi,
}

impl Checker<'_> {
    pub(crate) fn build_runtime_abi(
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

    pub(crate) fn fn_abi_from_ty(&mut self, ty: TyId) -> Option<FnRuntimeAbi> {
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

    pub(crate) fn expr_runtime_abi(&mut self, expr: &TirExpr) -> Option<FnRuntimeAbi> {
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

    pub(crate) fn adapt_fn_expr(&mut self, expr: TirExpr, target: &FnRuntimeAbi) -> TirExpr {
        let Some(actual) = self.expr_runtime_abi(&expr) else {
            return expr;
        };
        self.adapt_fn_expr_from_abi(expr, &actual, target)
    }

    pub(crate) fn adapt_fn_expr_from_abi(
        &mut self,
        mut expr: TirExpr,
        actual: &FnRuntimeAbi,
        target: &FnRuntimeAbi,
    ) -> TirExpr {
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

    pub(crate) fn pin_fn_uncommitted_eff_var(&mut self, ty: TyId) {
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

    pub(crate) fn pin_uncommitted_eff_vars_matching_actual(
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

    pub(crate) fn async_task_err_ty(&mut self, norm_effects: &EffectRow, span: Span) -> TyId {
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

    pub(crate) fn pin_arg_effect_var_for_with_ctx(&mut self, arg_expr: &TirExpr) {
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
}
