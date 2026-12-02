//! Effect row normalization, merging, ABI classification, and sub-effect unification.

use std::ops::ControlFlow;

use yuzu_base::{FxIndexSet, Span, fx_index_map, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};

use crate::ty::{
    EffVarId, EffectAbi, EffectRow, EffectTail, GenericArg, RecordRow, RowTail, RowVarId, TyId,
    TyInterner, TyKind, TyVarId, TyVisitor, VariantRow, walk_effect_row, walk_generic_arg,
    walk_record_row, walk_ty, walk_variant_row,
};
use crate::unify::row::{RecordRowSpec, VariantRowSpec};
use crate::unify::vars::EffVarState;
use crate::unify::{EffectJoinFrame, UnifyCtx, UnifyTable};

struct EffVarCollector<'a> {
    table: &'a UnifyTable,
    seen_tys: FxIndexSet<TyId>,
    out: FxIndexSet<EffVarId>,
}

impl TyVisitor for EffVarCollector<'_> {
    type Break = ();

    fn visit_ty(&mut self, tys: &TyInterner, id: TyId) -> ControlFlow<()> {
        let id = self.table.resolve(tys, id);
        if !self.seen_tys.insert(id) {
            return ControlFlow::Continue(());
        }
        walk_ty(self, tys, self.table, id)
    }

    fn visit_record_row(&mut self, tys: &TyInterner, row: &RecordRow) -> ControlFlow<()> {
        walk_record_row(self, tys, self.table, row)
    }

    fn visit_variant_row(&mut self, tys: &TyInterner, row: &VariantRow) -> ControlFlow<()> {
        walk_variant_row(self, tys, self.table, row)
    }

    fn visit_effect_row(&mut self, tys: &TyInterner, row: &EffectRow) -> ControlFlow<()> {
        walk_effect_row(self, tys, self.table, row)
    }

    fn visit_generic_arg(&mut self, tys: &TyInterner, arg: &GenericArg) -> ControlFlow<()> {
        walk_generic_arg(self, tys, self.table, arg)
    }

    fn visit_effect_tail(&mut self, tail: EffectTail) -> ControlFlow<()> {
        if let EffectTail::Infer(ev) = tail
            && matches!(
                self.table.vars.eff_var_state(ev),
                Some(EffVarState::Unbound { .. })
            )
        {
            self.out.insert(ev);
        }
        ControlFlow::Continue(())
    }
}

impl UnifyTable {
    /// Begin an order-independent effect join scope covering unbound top-level type inference
    /// variables and reachable effect variables in `roots` not already owned by an enclosing frame.
    pub fn enter_effect_join(&mut self, tys: &TyInterner, roots: &[TyId]) {
        let mut owned_ty = fx_index_set();
        let mut collector = EffVarCollector {
            table: self,
            seen_tys: fx_index_set(),
            out: fx_index_set(),
        };
        for &rty in roots {
            let resolved = self.resolve(tys, rty);
            if let TyKind::Infer(tv) = tys.get(resolved)
                && self.find_owning_ty_join_frame(*tv).is_none()
            {
                owned_ty.insert(*tv);
            }
            let _ = collector.visit_ty(tys, rty);
        }
        let mut owned_eff = fx_index_set();
        for ev in collector.out {
            if self.find_owning_eff_join_frame(ev).is_none() {
                owned_eff.insert(ev);
            }
        }
        self.effect_join_stack.push(EffectJoinFrame {
            ty_watermark: self.vars.ty_var_count(),
            owned_ty,
            eff_watermark: self.vars.eff_var_count(),
            owned_eff,
            deferred_close: Vec::new(),
        });
    }

    /// Finalize the active effect join scope, closing any frame-owned effect variable that remained
    /// unbound after absorbing closed/pure branches, elements, or arguments.
    pub fn exit_effect_join(&mut self) {
        let Some(frame) = self.effect_join_stack.pop() else {
            return;
        };
        for ev in frame.deferred_close {
            if matches!(
                self.vars.eff_var_state(ev),
                Some(EffVarState::Unbound { .. })
            ) {
                self.link_eff_var(ev, EffectRow::pure());
            }
        }
    }

    fn find_owning_eff_join_frame(&self, ev: EffVarId) -> Option<usize> {
        self.effect_join_stack
            .iter()
            .rposition(|frame| frame.owned_eff.contains(&ev))
    }

    fn find_owning_ty_join_frame(&self, tv: TyVarId) -> Option<usize> {
        self.effect_join_stack
            .iter()
            .rposition(|frame| frame.owned_ty.contains(&tv))
    }

    fn record_effect_join_open(
        &mut self,
        frame_idx: usize,
        ev: EffVarId,
        next_ev: Option<EffVarId>,
    ) {
        if let Some(frame) = self.effect_join_stack.get_mut(frame_idx) {
            let target = if let Some(next) = next_ev {
                frame.owned_eff.insert(next);
                next
            } else {
                frame.owned_eff.insert(ev);
                ev
            };
            frame.deferred_close.push(target);
        }
    }

    fn transfer_eff_join_ownership(&mut self, from_ev: EffVarId, to_ev: EffVarId) {
        if from_ev == to_ev || self.find_owning_eff_join_frame(to_ev).is_some() {
            return;
        }
        if let Some(frame_idx) = self.find_owning_eff_join_frame(from_ev) {
            let frame = &mut self.effect_join_stack[frame_idx];
            if to_ev.0 >= frame.eff_watermark {
                frame.owned_eff.insert(to_ev);
            }
        }
    }

    /// Link expected-position type variable `v` to `actual`, opening top-level closed function
    /// effect rows inside an active `EffectJoinFrame` so sibling branches/elements/arguments join
    /// order-independently without violating container ABI strictness.
    pub(super) fn link_expected_ty_var(&mut self, tys: &mut TyInterner, v: TyVarId, actual: TyId) {
        if self.container_depth == 0
            && self.fn_depth == 0
            && let Some(frame_idx) = self.find_owning_ty_join_frame(v)
        {
            match tys.get(actual).clone() {
                TyKind::Fn {
                    is_async,
                    params,
                    ret,
                    effects,
                } => {
                    let norm = self.normalize_effect_row(&effects);
                    match norm.tail {
                        EffectTail::Closed => {
                            let next_ev = self.vars.fresh_eff_var(norm.pinned_with_ctx, false);
                            let open_eff = EffectRow {
                                ask: norm.ask,
                                throw: norm.throw,
                                tail: EffectTail::Infer(next_ev),
                                pinned_with_ctx: norm.pinned_with_ctx,
                            };
                            let open_fn = tys.alloc(TyKind::Fn {
                                is_async,
                                params,
                                ret,
                                effects: open_eff,
                            });
                            self.vars.link_ty_var(v, open_fn);
                            self.record_effect_join_open(frame_idx, next_ev, None);
                            return;
                        }
                        EffectTail::Infer(other_ev) => {
                            self.vars.link_ty_var(v, actual);
                            if self.find_owning_eff_join_frame(other_ev).is_none() {
                                let frame = &mut self.effect_join_stack[frame_idx];
                                if other_ev.0 >= frame.eff_watermark {
                                    frame.owned_eff.insert(other_ev);
                                }
                            }
                            return;
                        }
                        EffectTail::Param(_) | EffectTail::Error => {}
                    }
                }
                TyKind::Infer(other_v) => {
                    self.vars.link_ty_var(v, actual);
                    if other_v != v && self.find_owning_ty_join_frame(other_v).is_none() {
                        let frame = &mut self.effect_join_stack[frame_idx];
                        if other_v.0 >= frame.ty_watermark {
                            frame.owned_ty.insert(other_v);
                        }
                    }
                    return;
                }
                _ => {}
            }
        }
        self.vars.link_ty_var(v, actual);
    }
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

        let strict_abi = self.container_depth > 0 || self.fn_depth >= 2;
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
                let owner_frame = (!strict_abi && act.tail == EffectTail::Closed)
                    .then(|| self.find_owning_eff_join_frame(ev))
                    .flatten();
                if let Some(frame_idx) = owner_frame {
                    // In adaptable join positions (`actual ⊆ ?ev`), do not close `?ev` on a
                    // closed/pure sibling so remaining siblings sharing `?ev` can join.
                    if act.ask.is_some() || act.throw.is_some() || act.pinned_with_ctx {
                        let next_ev = self.vars.fresh_eff_var(
                            act.pinned_with_ctx || self.is_eff_var_pinned_with_ctx(ev),
                            false,
                        );
                        let open_act = EffectRow {
                            ask: act.ask,
                            throw: act.throw,
                            tail: EffectTail::Infer(next_ev),
                            pinned_with_ctx: act.pinned_with_ctx,
                        };
                        if self.occurs_eff_in_row(tys, ev, &open_act) {
                            diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0302,
                                    "infinite effect row detected (occurs check)",
                                )
                                .with_primary_label(span, "cyclic effect row"),
                            );
                        } else {
                            self.link_eff_var(ev, open_act);
                            self.record_effect_join_open(frame_idx, ev, Some(next_ev));
                        }
                    } else {
                        self.record_effect_join_open(frame_idx, ev, None);
                    }
                } else if self.occurs_eff_in_row(tys, ev, &act) {
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0302,
                            "infinite effect row detected (occurs check)",
                        )
                        .with_primary_label(span, "cyclic effect row"),
                    );
                } else {
                    let act_tail = act.tail;
                    self.link_eff_var(ev, act);
                    if let EffectTail::Infer(other_ev) = act_tail {
                        self.transfer_eff_join_ownership(ev, other_ev);
                    }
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
                    let exp_tail = exp.tail;
                    self.link_eff_var(ev, exp);
                    if let EffectTail::Infer(other_ev) = exp_tail {
                        self.transfer_eff_join_ownership(ev, other_ev);
                    }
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
                    let owner_frame = (!strict_abi && other == EffectTail::Closed)
                        .then(|| self.find_owning_eff_join_frame(ev))
                        .flatten();
                    if owner_frame.is_none()
                        || extra_ask.is_some()
                        || extra_throw.is_some()
                        || act.pinned_with_ctx
                    {
                        let next_ev = if other == EffectTail::Infer(ev) || owner_frame.is_some() {
                            let pinned = act.pinned_with_ctx || self.is_eff_var_pinned_with_ctx(ev);
                            if self.is_eff_var_no_throw(ev) {
                                Some(self.fresh_eff_var_no_throw(pinned))
                            } else {
                                Some(self.vars.fresh_eff_var(pinned, false))
                            }
                        } else {
                            None
                        };
                        let next_tail = next_ev.map_or(other, EffectTail::Infer);
                        let linked_row = EffectRow {
                            ask: extra_ask,
                            throw: extra_throw,
                            tail: next_tail,
                            pinned_with_ctx: act.pinned_with_ctx,
                        };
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
                            if let Some(frame_idx) = owner_frame {
                                self.record_effect_join_open(frame_idx, ev, next_ev);
                            } else if let EffectTail::Infer(other_ev) = next_tail {
                                self.transfer_eff_join_ownership(ev, other_ev);
                            }
                        }
                    } else if let Some(frame_idx) = owner_frame {
                        self.record_effect_join_open(frame_idx, ev, None);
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
