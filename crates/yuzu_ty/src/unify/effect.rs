//! Effect row normalization, merging, ABI classification, and sub-effect unification.

use yuzu_base::{Span, fx_index_map, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};

use crate::ty::{
    EffVarId, EffectAbi, EffectRow, EffectTail, RowTail, RowVarId, TyInterner, VariantRow,
};
use crate::unify::row::{RecordRowSpec, VariantRowSpec};
use crate::unify::vars::EffVarState;
use crate::unify::{UnifyCtx, UnifyTable};

impl UnifyTable {
    /// Pin an existing effect inference variable (and its link chain) to `WithCtx` ABI.
    pub fn pin_eff_var_with_ctx(&mut self, ev: EffVarId) {
        self.vars.pin_eff_var_with_ctx(ev);
    }

    /// Allocate a fresh effect inference variable pinned to `WithCtx` runtime ABI.
    /// Used when a polymorphic `..E` parameter appears inside a compound container or
    /// deeply nested function type (`fn_depth >= 2`), where the generic callee always
    /// uses `WithCtx` ABI and cannot adapt elements in place.
    pub fn fresh_eff_var_pinned_with_ctx(&mut self) -> EffVarId {
        self.vars.fresh_eff_var(true, false)
    }

    pub fn fresh_eff_var_no_throw(&mut self, pinned_with_ctx: bool) -> EffVarId {
        self.vars.fresh_eff_var(pinned_with_ctx, true)
    }

    #[must_use]
    pub fn is_eff_var_pinned_with_ctx(&self, ev: EffVarId) -> bool {
        self.vars.is_eff_var_pinned_with_ctx(ev)
    }

    #[must_use]
    pub fn is_eff_var_no_throw(&self, ev: EffVarId) -> bool {
        self.vars.is_eff_var_no_throw(ev)
    }

    /// Mark an effect inference variable as forbidding any `Throw` effects (`no_throw = true`),
    /// emitting `E0402` if it is already linked to a non-empty `Throw` row or polymorphic tail.
    pub fn enforce_eff_var_no_throw(
        &mut self,
        ev: EffVarId,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        self.vars.enforce_eff_var_no_throw(ev, span, diagnostics);
    }

    /// Link an unbound effect inference variable to a fresh open `Throw` row variable `rv` plus a
    /// fresh `no_throw` continuation effect variable (preserving any `WithCtx` pin), so `async fn<..E>`
    /// calls propagate inferred `Throw` cases into `Task<T, E>` without allowing later throws to bypass `rv`.
    pub fn link_eff_var_throw_row(&mut self, ev: EffVarId, rv: RowVarId) {
        let pinned = self.is_eff_var_pinned_with_ctx(ev);
        let next_ev = self.fresh_eff_var_no_throw(pinned);
        self.link_eff_var(
            ev,
            EffectRow::new(
                None,
                Some(VariantRow::open(fx_index_map(), RowTail::Infer(rv))),
                EffectTail::Infer(next_ev),
            ),
        );
    }

    /// Compute the runtime Effect ABI for an [`EffectRow`], taking pinned `WithCtx` inference
    /// variables into account while leaving unpinned inference variables `Pure` until linked.
    #[must_use]
    pub fn effect_row_abi(&self, row: &EffectRow) -> EffectAbi {
        let norm = self.normalize_effect_row(row);
        if norm.pinned_with_ctx || norm.ask.is_some() || matches!(norm.tail, EffectTail::Param(_)) {
            return EffectAbi::WithCtx;
        }
        EffectAbi::Pure
    }

    #[must_use]
    pub fn is_effect_row_abi_committed(&self, row: &EffectRow) -> bool {
        let norm = self.normalize_effect_row(row);
        if norm.pinned_with_ctx {
            return true;
        }
        match norm.tail {
            EffectTail::Error => false,
            EffectTail::Closed | EffectTail::Param(_) => true,
            EffectTail::Infer(_) => norm.ask.is_some(),
        }
    }

    /// Link an effect row variable `ev` to `row`, propagating `pinned_with_ctx` and `no_throw`
    /// flags along any remaining effect variable link chain.
    pub fn link_eff_var(&mut self, ev: EffVarId, row: EffectRow) {
        self.vars.link_eff_var(ev, row);
    }

    /// Flatten linked effect variables in an [`EffectRow`] without emitting diagnostics.
    #[must_use]
    pub fn normalize_effect_row(&self, row: &EffectRow) -> EffectRow {
        self.vars.normalize_effect_row(row)
    }

    /// Merge two effect rows into a single validated [`EffectRow`], unifying overlapping `Ask`
    /// fields and `Throw` payloads, combining tails, and enforcing Lacks constraints.
    pub fn merge_effect_rows(
        &mut self,
        tys: &mut TyInterner,
        ctx: UnifyCtx<'_>,
        base: &EffectRow,
        extra: &EffectRow,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> EffectRow {
        let mut out = self.normalize_and_validate_effect_row(tys, ctx, base, span, diagnostics);
        let flat_extra = self.normalize_and_validate_effect_row(tys, ctx, extra, span, diagnostics);
        out.pinned_with_ctx |= flat_extra.pinned_with_ctx;
        if let Some(extra_ask) = &flat_extra.ask {
            self.merge_row_into_generic::<RecordRowSpec>(
                tys,
                ctx,
                &mut out.ask,
                extra_ask,
                span,
                diagnostics,
            );
        }
        if let Some(extra_throw) = &flat_extra.throw {
            self.merge_row_into_generic::<VariantRowSpec>(
                tys,
                ctx,
                &mut out.throw,
                extra_throw,
                span,
                diagnostics,
            );
        }
        // Re-normalize both tails in case unifying overlapping `Ask`/`Throw` entries linked them.
        out = self.normalize_and_validate_effect_row(tys, ctx, &out, span, diagnostics);
        let extra_tail_norm = self.normalize_and_validate_effect_row(
            tys,
            ctx,
            &EffectRow::new(None, None, flat_extra.tail),
            span,
            diagnostics,
        );
        out.pinned_with_ctx |= extra_tail_norm.pinned_with_ctx;
        if let Some(extra_ask) = &extra_tail_norm.ask {
            self.merge_row_into_generic::<RecordRowSpec>(
                tys,
                ctx,
                &mut out.ask,
                extra_ask,
                span,
                diagnostics,
            );
        }
        if let Some(extra_throw) = &extra_tail_norm.throw {
            self.merge_row_into_generic::<VariantRowSpec>(
                tys,
                ctx,
                &mut out.throw,
                extra_throw,
                span,
                diagnostics,
            );
        }
        if extra_tail_norm.ask.is_some() || extra_tail_norm.throw.is_some() {
            out = self.normalize_and_validate_effect_row(tys, ctx, &out, span, diagnostics);
        }
        if out.tail == EffectTail::Closed {
            out.tail = extra_tail_norm.tail;
        } else if extra_tail_norm.tail != EffectTail::Closed && extra_tail_norm.tail != out.tail {
            self.unify_effect_rows(
                tys,
                ctx,
                &EffectRow::new(None, None, out.tail),
                &EffectRow::new(None, None, extra_tail_norm.tail),
                span,
                diagnostics,
            );
        }
        self.normalize_and_validate_effect_row(tys, ctx, &out, span, diagnostics)
    }

    /// Flatten linked effect variables in an [`EffectRow`], unifying any overlapping `Ask` field
    /// types / `Throw` payloads and checking compatibility of combined open row tails.
    pub fn normalize_and_validate_effect_row(
        &mut self,
        tys: &mut TyInterner,
        ctx: UnifyCtx<'_>,
        row: &EffectRow,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> EffectRow {
        let mut ask = row.ask.as_ref().map(|r| self.normalize_record_row(r));
        let mut throw = row.throw.as_ref().map(|v| self.normalize_variant_row(v));
        let mut tail = row.tail;
        let mut pinned_with_ctx = row.pinned_with_ctx;
        let mut visited = fx_index_set();
        while let EffectTail::Infer(ev) = tail {
            if !visited.insert(ev) {
                tail = EffectTail::Error;
                break;
            }
            let next_opt = match self.vars.eff_var_state(ev) {
                Some(EffVarState::Linked {
                    row: next,
                    pinned_with_ctx: ev_pinned,
                    ..
                }) => {
                    pinned_with_ctx |= *ev_pinned || next.pinned_with_ctx;
                    Some(next.clone())
                }
                Some(EffVarState::Unbound {
                    pinned_with_ctx: ev_pinned,
                    ..
                }) => {
                    pinned_with_ctx |= *ev_pinned;
                    None
                }
                None => None,
            };
            let Some(next) = next_opt else {
                break;
            };
            if let Some(next_ask) = &next.ask {
                self.merge_row_into_generic::<RecordRowSpec>(
                    tys,
                    ctx,
                    &mut ask,
                    next_ask,
                    span,
                    diagnostics,
                );
            }
            if let Some(next_throw) = &next.throw {
                self.merge_row_into_generic::<VariantRowSpec>(
                    tys,
                    ctx,
                    &mut throw,
                    next_throw,
                    span,
                    diagnostics,
                );
            }
            tail = next.tail;
        }
        EffectRow {
            ask,
            throw,
            tail,
            pinned_with_ctx,
        }
    }

    /// Check/unify effect rows (`actual ⊆ expected` upper-bound check, plus `..?e` linking).
    pub fn unify_effect_rows(
        &mut self,
        tys: &mut TyInterner,
        ctx: UnifyCtx<'_>,
        raw_exp: &EffectRow,
        raw_act: &EffectRow,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let exp = self.normalize_and_validate_effect_row(tys, ctx, raw_exp, span, diagnostics);
        let act = self.normalize_and_validate_effect_row(tys, ctx, raw_act, span, diagnostics);

        if matches!(exp.tail, EffectTail::Error) || matches!(act.tail, EffectTail::Error) {
            return;
        }

        let exp_tail_allows_ask = matches!(exp.tail, EffectTail::Infer(_));
        let exp_tail_allows_throw =
            matches!(exp.tail, EffectTail::Infer(ev) if !self.is_eff_var_no_throw(ev));

        // Pure inference variable absorbs the concrete/polymorphic effect row directly.
        if let EffectTail::Infer(ev) = exp.tail
            && exp.ask.is_none()
            && exp.throw.is_none()
            && !self.is_eff_var_no_throw(ev)
            && (act.tail != EffectTail::Infer(ev) || (act.ask.is_none() && act.throw.is_none()))
        {
            if act.tail != EffectTail::Infer(ev) {
                if self.occurs_eff_in_row(tys, ev, &act) {
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0302,
                            "infinite effect row detected (occurs check)",
                        )
                        .with_primary_label(span, "cyclic effect row"),
                    );
                } else {
                    self.link_eff_var(ev, act);
                }
            }
            return;
        }
        if let EffectTail::Infer(ev) = act.tail
            && act.ask.is_none()
            && act.throw.is_none()
            && !self.is_eff_var_no_throw(ev)
        {
            if exp.tail != EffectTail::Infer(ev) {
                if self.occurs_eff_in_row(tys, ev, &exp) {
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0302,
                            "infinite effect row detected (occurs check)",
                        )
                        .with_primary_label(span, "cyclic effect row"),
                    );
                } else {
                    self.link_eff_var(ev, exp);
                }
            }
            return;
        }

        let extra_ask = self.unify_effect_subrow_generic::<RecordRowSpec>(
            tys,
            ctx,
            (exp.ask.as_ref(), act.ask.as_ref()),
            exp_tail_allows_ask,
            span,
            diagnostics,
        );
        let extra_throw = self.unify_effect_subrow_generic::<VariantRowSpec>(
            tys,
            ctx,
            (exp.throw.as_ref(), act.throw.as_ref()),
            exp_tail_allows_throw,
            span,
            diagnostics,
        );

        // Re-check tails in case Ask/Throw overlap unification linked `exp.tail` or `act.tail`.
        let exp_tail_now = self.normalize_effect_row(&EffectRow::new(None, None, exp.tail));
        let act_tail_now = self.normalize_effect_row(&EffectRow::new(None, None, act.tail));
        let exp_tail_changed = exp_tail_now.tail != exp.tail
            || exp_tail_now.ask.is_some()
            || exp_tail_now.throw.is_some();
        let act_tail_changed = act_tail_now.tail != act.tail
            || act_tail_now.ask.is_some()
            || act_tail_now.throw.is_some();
        if exp_tail_changed || act_tail_changed {
            self.unify_effect_rows(
                tys,
                ctx,
                &EffectRow::new(exp.ask, exp.throw, exp.tail),
                &EffectRow::new(extra_ask, extra_throw, act.tail),
                span,
                diagnostics,
            );
            return;
        }

        match (exp.tail, act.tail) {
            (EffectTail::Infer(ev), other) => {
                if self.is_eff_var_no_throw(ev) {
                    match other {
                        EffectTail::Param(_) => {
                            diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0402,
                                    "cannot propagate opaque polymorphic effect `..E` where `Throw` is forbidden",
                                )
                                .with_primary_label(span, "incompatible polymorphic effect"),
                            );
                        }
                        EffectTail::Infer(other_ev) if other_ev != ev => {
                            self.enforce_eff_var_no_throw(other_ev, span, diagnostics);
                        }
                        _ => {}
                    }
                }
                if other != EffectTail::Infer(ev) || extra_ask.is_some() || extra_throw.is_some() {
                    let next_tail = if other == EffectTail::Infer(ev) {
                        if self.is_eff_var_no_throw(ev) {
                            EffectTail::Infer(
                                self.fresh_eff_var_no_throw(self.is_eff_var_pinned_with_ctx(ev)),
                            )
                        } else {
                            EffectTail::Infer(self.fresh_eff_var())
                        }
                    } else {
                        other
                    };
                    let linked_row = EffectRow::new(extra_ask, extra_throw, next_tail);
                    if self.occurs_eff_in_row(tys, ev, &linked_row) {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0302,
                                "infinite effect row detected (occurs check)",
                            )
                            .with_primary_label(span, "cyclic effect row"),
                        );
                    } else {
                        self.link_eff_var(ev, linked_row);
                    }
                }
            }
            (_, EffectTail::Closed) => {}
            (EffectTail::Param(p1), EffectTail::Param(p2)) if p1 == p2 => {}
            (other, EffectTail::Infer(ev)) => {
                if other != EffectTail::Infer(ev) {
                    if self.is_eff_var_no_throw(ev) && matches!(other, EffectTail::Param(_)) {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0402,
                                "cannot propagate opaque polymorphic effect `..E` where `Throw` is forbidden",
                            )
                            .with_primary_label(span, "incompatible polymorphic effect"),
                        );
                    } else {
                        self.link_eff_var(ev, EffectRow::new(None, None, other));
                    }
                }
            }
            _ => {
                diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0401,
                        "incompatible effect row polymorphism (`..E`)",
                    )
                    .with_primary_label(span, "effect row tails do not match"),
                );
            }
        }
    }
}
