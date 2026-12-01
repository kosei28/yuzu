//! Rémy Row Unification with Lacks constraints, opaque type transparency, and coinductive
//! equi-recursive alias/opaque unification.

use yuzu_base::{FxIndexMap, FxIndexSet, Interner, Span, Symbol, fx_index_map, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_resolve::{ScopeOwner, TypeParamId};

use crate::ty::{
    CanonArg, CanonTy, EffVarId, EffectAbi, EffectRow, EffectTail, GenericArg, RecordRow, RowKind,
    RowTail, RowVarId, TyId, TyInterner, TyKind, TyVarId, VariantRow,
};

const MAX_UNFOLD_DEPTH: u32 = 64;

/// Ambient scope context passed to [`UnifyTable::unify`].
#[derive(Copy, Clone, Debug)]
pub struct UnifyCtx<'a> {
    pub interner: &'a Interner,
    pub transparent_scopes: &'a FxIndexSet<ScopeOwner>,
    pub param_lacks: &'a FxIndexMap<TypeParamId, FxIndexSet<Symbol>>,
}

#[derive(Copy, Clone, Debug)]
enum TyVarState {
    Unbound,
    Linked(TyId),
}

#[derive(Clone, Debug)]
enum RowVarState {
    Unbound {
        kind: RowKind,
        lacks: FxIndexSet<Symbol>,
    },
    LinkedRecord(RecordRow),
    LinkedVariant(VariantRow),
}

#[derive(Clone, Debug)]
enum EffVarState {
    Unbound {
        pinned_with_ctx: bool,
        /// `true` when this effect var was split off after its `Throw` portion was bound to a
        /// separate `Task` error row variable; prevents smuggling additional `Throw` effects.
        no_throw: bool,
    },
    Linked {
        row: EffectRow,
        /// Preserves `WithCtx` runtime ABI pinning without injecting a fake `Ask<{}>` effect.
        pinned_with_ctx: bool,
    },
}

/// Conflict discovered when enforcing a `Lacks` label constraint on an already-linked row var.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum RowLacksConflict {
    /// The row variable was already linked to a concrete row containing the forbidden label.
    AlreadyPresent,
    /// The row variable was linked to a rigid polymorphic row parameter tail (`..R`/`..V`).
    ParamTail(TypeParamId),
}

/// Union-Find unification engine for types (`?T`), Rémy rows (`..?r` / `..?v`), and effect rows (`..?e`).
#[derive(Clone, Debug, Default)]
pub struct UnifyTable {
    ty_vars: Vec<TyVarState>,
    row_vars: Vec<RowVarState>,
    eff_vars: Vec<EffVarState>,
    /// Coinductive assumption set keyed by exact canonical structural keys (handles generic recursive aliases).
    active_pairs: FxIndexSet<(CanonTy, CanonTy)>,
    unfold_depth: u32,
    /// Non-zero when unifying inside an existing compound container (Record/Tuple/Array/Variant/etc.),
    /// where `Pure` vs `WithCtx` function ABI coercion cannot insert an adapter.
    container_depth: u32,
    /// Nesting depth of `TyKind::Fn` currently being unified (`0` = top-level fn, `1` = direct
    /// param/return fn adaptable via `FnRuntimeAbi`, `>= 2` = deeply nested fn not adaptable).
    fn_depth: u32,
}

impl UnifyTable {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    pub fn fresh_var(&mut self, tys: &mut TyInterner) -> TyId {
        let id = TyVarId(u32::try_from(self.ty_vars.len()).unwrap_or(u32::MAX));
        self.ty_vars.push(TyVarState::Unbound);
        tys.alloc(TyKind::Infer(id))
    }

    pub fn fresh_row_var(&mut self, kind: RowKind, lacks: FxIndexSet<Symbol>) -> RowVarId {
        let id = RowVarId(u32::try_from(self.row_vars.len()).unwrap_or(u32::MAX));
        self.row_vars.push(RowVarState::Unbound { kind, lacks });
        id
    }

    pub fn fresh_eff_var(&mut self) -> EffVarId {
        let id = EffVarId(u32::try_from(self.eff_vars.len()).unwrap_or(u32::MAX));
        self.eff_vars.push(EffVarState::Unbound {
            pinned_with_ctx: false,
            no_throw: false,
        });
        id
    }

    pub fn enter_fn_depth(&mut self) {
        self.fn_depth += 1;
    }

    pub fn exit_fn_depth(&mut self) {
        self.fn_depth = self.fn_depth.saturating_sub(1);
    }

    pub fn enter_container_depth(&mut self) {
        self.container_depth += 1;
    }

    pub fn exit_container_depth(&mut self) {
        self.container_depth = self.container_depth.saturating_sub(1);
    }

    /// Pin an existing unbound effect inference variable to `WithCtx` ABI.
    pub fn pin_eff_var_with_ctx(&mut self, ev: EffVarId) {
        let mut cur = ev;
        let mut visited = fx_index_set();
        while visited.insert(cur) {
            match self.eff_vars.get_mut(cur.0 as usize) {
                Some(EffVarState::Unbound {
                    pinned_with_ctx, ..
                }) => {
                    *pinned_with_ctx = true;
                    return;
                }
                Some(EffVarState::Linked {
                    row: next,
                    pinned_with_ctx,
                }) => {
                    *pinned_with_ctx = true;
                    match next.tail {
                        EffectTail::Infer(next_ev) => cur = next_ev,
                        _ => return,
                    }
                }
                None => return,
            }
        }
    }

    /// Allocate a fresh effect inference variable pinned to `WithCtx` runtime ABI.
    /// Used when a polymorphic `..E` parameter appears inside a compound container or
    /// deeply nested function type (`fn_depth >= 2`), where the generic callee always
    /// uses `WithCtx` ABI and cannot adapt elements in place.
    pub fn fresh_eff_var_pinned_with_ctx(&mut self) -> EffVarId {
        let id = EffVarId(u32::try_from(self.eff_vars.len()).unwrap_or(u32::MAX));
        self.eff_vars.push(EffVarState::Unbound {
            pinned_with_ctx: true,
            no_throw: false,
        });
        id
    }

    pub fn fresh_eff_var_no_throw(&mut self, pinned_with_ctx: bool) -> EffVarId {
        let id = EffVarId(u32::try_from(self.eff_vars.len()).unwrap_or(u32::MAX));
        self.eff_vars.push(EffVarState::Unbound {
            pinned_with_ctx,
            no_throw: true,
        });
        id
    }

    #[must_use]
    pub fn is_eff_var_pinned_with_ctx(&self, ev: EffVarId) -> bool {
        matches!(
            self.eff_vars.get(ev.0 as usize),
            Some(EffVarState::Unbound {
                pinned_with_ctx: true,
                ..
            })
        )
    }

    #[must_use]
    pub fn is_eff_var_no_throw(&self, ev: EffVarId) -> bool {
        matches!(
            self.eff_vars.get(ev.0 as usize),
            Some(EffVarState::Unbound { no_throw: true, .. })
        )
    }

    /// Mark an effect inference variable as forbidding any `Throw` effects (`no_throw = true`),
    /// emitting `E0402` if it is already linked to a non-empty `Throw` row or polymorphic tail.
    pub fn enforce_eff_var_no_throw(
        &mut self,
        ev: EffVarId,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let mut cur = ev;
        let mut visited = fx_index_set();
        while visited.insert(cur) {
            match self.eff_vars.get_mut(cur.0 as usize) {
                Some(EffVarState::Unbound { no_throw, .. }) => {
                    *no_throw = true;
                    return;
                }
                Some(EffVarState::Linked { row: next, .. }) => {
                    let has_throw = next.throw.as_ref().is_some_and(|v| {
                        !v.cases.is_empty() || !matches!(v.tail, RowTail::Closed | RowTail::Error)
                    });
                    if has_throw {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0402,
                                "cannot introduce undeclared `Throw` effect after `Task` error row was fixed",
                            )
                            .with_primary_label(span, "unexpected `Throw` effect"),
                        );
                        return;
                    }
                    match next.tail {
                        EffectTail::Infer(next_ev) => cur = next_ev,
                        EffectTail::Param(_) => {
                            diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0402,
                                    "cannot propagate opaque polymorphic effect `..E` where `Throw` is forbidden",
                                )
                                .with_primary_label(span, "incompatible polymorphic effect"),
                            );
                            return;
                        }
                        EffectTail::Closed | EffectTail::Error => return,
                    }
                }
                None => return,
            }
        }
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

    fn enforce_row_lacks_all(
        &mut self,
        rv: RowVarId,
        labels: impl IntoIterator<Item = Symbol>,
        ctx: UnifyCtx<'_>,
        noun: &str,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        for label in labels {
            match self.add_row_lacks(rv, label) {
                Ok(()) => {}
                Err(RowLacksConflict::AlreadyPresent) => {
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0311,
                            format!(
                                "duplicate {noun} `{}` violates row lacks constraint",
                                ctx.interner.resolve(label)
                            ),
                        )
                        .with_primary_label(span, "duplicate row label"),
                    );
                }
                Err(RowLacksConflict::ParamTail(tp)) => {
                    if !ctx.param_lacks.get(&tp).is_some_and(|s| s.contains(&label)) {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "row parameter is not guaranteed to lack {noun} `{}`",
                                    ctx.interner.resolve(label)
                                ),
                            )
                            .with_primary_label(
                                span,
                                "missing lacks constraint on rigid row parameter",
                            ),
                        );
                    }
                }
            }
        }
    }

    /// Link an unbound effect row variable `ev` to `row`.
    /// If `ev` (or `row`) is pinned to `WithCtx`, preserve `WithCtx` ABI via `pinned_with_ctx`
    /// without injecting a synthetic `Ask<{}>` requirement.
    pub fn link_eff_var(&mut self, ev: EffVarId, row: EffectRow) {
        let linked = self.normalize_effect_row(&row);
        let pinned = self.is_eff_var_pinned_with_ctx(ev) || linked.pinned_with_ctx;
        let forbid_throw = self.is_eff_var_no_throw(ev);
        if pinned
            && let EffectTail::Infer(other_ev) = linked.tail
            && other_ev != ev
            && let Some(EffVarState::Unbound {
                pinned_with_ctx, ..
            }) = self.eff_vars.get_mut(other_ev.0 as usize)
        {
            *pinned_with_ctx = true;
        }
        if forbid_throw
            && let EffectTail::Infer(other_ev) = linked.tail
            && other_ev != ev
            && let Some(EffVarState::Unbound { no_throw, .. }) =
                self.eff_vars.get_mut(other_ev.0 as usize)
        {
            *no_throw = true;
        }
        if let Some(slot) = self.eff_vars.get_mut(ev.0 as usize) {
            *slot = EffVarState::Linked {
                row: linked,
                pinned_with_ctx: pinned,
            };
        }
    }

    /// Close an unbound record row variable `rv` (links its remaining open tail to `RowTail::Closed`).
    pub fn close_record_row_var(&mut self, rv: RowVarId) {
        let flat = self.normalize_record_row(&RecordRow::open(fx_index_map(), RowTail::Infer(rv)));
        if let RowTail::Infer(tail_rv) = flat.tail
            && let Some(slot) = self.row_vars.get_mut(tail_rv.0 as usize)
        {
            *slot = RowVarState::LinkedRecord(RecordRow::closed(fx_index_map()));
        }
    }

    /// Close an unbound variant row variable `rv` (links its remaining open tail to `RowTail::Closed`).
    pub fn close_variant_row_var(&mut self, rv: RowVarId) {
        let flat =
            self.normalize_variant_row(&VariantRow::open(fx_index_map(), RowTail::Infer(rv)));
        if let RowTail::Infer(tail_rv) = flat.tail
            && let Some(slot) = self.row_vars.get_mut(tail_rv.0 as usize)
        {
            *slot = RowVarState::LinkedVariant(VariantRow::closed(fx_index_map()));
        }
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
            let next_opt = match self.eff_vars.get(ev.0 as usize) {
                Some(EffVarState::Linked {
                    row: next,
                    pinned_with_ctx: ev_pinned,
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
                _ => None,
            };
            let Some(next) = next_opt else {
                break;
            };
            if let Some(next_ask) = &next.ask {
                let mut flat_next = self.normalize_record_row(next_ask);
                match &mut ask {
                    Some(cur) => {
                        let mut unified_keys = fx_index_set();
                        loop {
                            let mut common: Vec<(TyId, TyId)> = Vec::new();
                            for (&k, &v) in &flat_next.fields {
                                if let Some(&prev) = cur.fields.get(&k)
                                    && unified_keys.insert(k)
                                {
                                    common.push((prev, v));
                                }
                            }
                            for (prev, v) in common {
                                self.container_depth += 1;
                                self.unify(tys, ctx, prev, v, span, diagnostics);
                                self.container_depth -= 1;
                            }
                            let next_cur = self.normalize_record_row(cur);
                            let next_flat = self.normalize_record_row(&flat_next);
                            let changed = next_cur.tail != cur.tail
                                || next_flat.tail != flat_next.tail
                                || next_cur.fields.len() != cur.fields.len()
                                || next_flat.fields.len() != flat_next.fields.len();
                            *cur = next_cur;
                            flat_next = next_flat;
                            if !changed {
                                break;
                            }
                        }
                        for (&k, &v) in &flat_next.fields {
                            cur.fields.entry(k).or_insert(v);
                        }
                        if cur.tail == RowTail::Closed {
                            cur.tail = flat_next.tail;
                        } else if flat_next.tail != RowTail::Closed && flat_next.tail != cur.tail {
                            if matches!(cur.tail, RowTail::Infer(_))
                                || matches!(flat_next.tail, RowTail::Infer(_))
                            {
                                let r1 = RecordRow::open(fx_index_map(), cur.tail);
                                let r2 = RecordRow::open(fx_index_map(), flat_next.tail);
                                self.container_depth += 1;
                                self.unify_record_rows(tys, ctx, &r1, &r2, span, diagnostics);
                                self.container_depth -= 1;
                                *cur = self.normalize_record_row(cur);
                            } else {
                                diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0401,
                                        "cannot combine multiple distinct polymorphic `Ask` row tails",
                                    )
                                    .with_primary_label(span, "conflicting polymorphic `Ask` row tails"),
                                );
                            }
                        }
                        let labels: Vec<Symbol> = cur.fields.keys().copied().collect();
                        match cur.tail {
                            RowTail::Infer(rv) => {
                                self.enforce_row_lacks_all(
                                    rv,
                                    labels,
                                    ctx,
                                    "field",
                                    span,
                                    diagnostics,
                                );
                            }
                            RowTail::Param(tp) => {
                                for label in labels {
                                    if !ctx.param_lacks.get(&tp).is_some_and(|s| s.contains(&label))
                                    {
                                        diagnostics.push(
                                            Diagnostic::error(
                                                ErrorCode::E0311,
                                                format!(
                                                    "row parameter is not guaranteed to lack field `{}`",
                                                    ctx.interner.resolve(label)
                                                ),
                                            )
                                            .with_primary_label(
                                                span,
                                                "missing lacks constraint on rigid row parameter",
                                            ),
                                        );
                                    }
                                }
                            }
                            RowTail::Closed | RowTail::Error => {}
                        }
                    }
                    None => ask = Some(flat_next),
                }
            }
            if let Some(next_throw) = &next.throw {
                let mut flat_next = self.normalize_variant_row(next_throw);
                match &mut throw {
                    Some(cur) => {
                        let mut unified_tags = fx_index_set();
                        loop {
                            let mut common: Vec<(Symbol, Option<TyId>, Option<TyId>)> = Vec::new();
                            for (&tag, &p) in &flat_next.cases {
                                if let Some(&prev) = cur.cases.get(&tag)
                                    && unified_tags.insert(tag)
                                {
                                    common.push((tag, prev, p));
                                }
                            }
                            for (tag, prev, p) in common {
                                match (prev, p) {
                                    (Some(t1), Some(t2)) => {
                                        self.container_depth += 1;
                                        self.unify(tys, ctx, t1, t2, span, diagnostics);
                                        self.container_depth -= 1;
                                    }
                                    (None, None) => {}
                                    _ => {
                                        diagnostics.push(
                                            Diagnostic::error(
                                                ErrorCode::E0312,
                                                format!(
                                                    "variant tag `#{}` payload mismatch when merging `Throw` effects",
                                                    ctx.interner.resolve(tag)
                                                ),
                                            )
                                            .with_primary_label(span, "payload mismatch"),
                                        );
                                    }
                                }
                            }
                            let next_cur = self.normalize_variant_row(cur);
                            let next_flat = self.normalize_variant_row(&flat_next);
                            let changed = next_cur.tail != cur.tail
                                || next_flat.tail != flat_next.tail
                                || next_cur.cases.len() != cur.cases.len()
                                || next_flat.cases.len() != flat_next.cases.len();
                            *cur = next_cur;
                            flat_next = next_flat;
                            if !changed {
                                break;
                            }
                        }
                        for (&tag, &p) in &flat_next.cases {
                            cur.cases.entry(tag).or_insert(p);
                        }
                        if cur.tail == RowTail::Closed {
                            cur.tail = flat_next.tail;
                        } else if flat_next.tail != RowTail::Closed && flat_next.tail != cur.tail {
                            if matches!(cur.tail, RowTail::Infer(_))
                                || matches!(flat_next.tail, RowTail::Infer(_))
                            {
                                let v1 = VariantRow::open(fx_index_map(), cur.tail);
                                let v2 = VariantRow::open(fx_index_map(), flat_next.tail);
                                self.container_depth += 1;
                                self.unify_variant_rows(tys, ctx, &v1, &v2, span, diagnostics);
                                self.container_depth -= 1;
                                *cur = self.normalize_variant_row(cur);
                            } else {
                                diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0402,
                                        "cannot combine multiple distinct polymorphic `Throw` row tails",
                                    )
                                    .with_primary_label(span, "conflicting polymorphic `Throw` row tails"),
                                );
                            }
                        }
                        let labels: Vec<Symbol> = cur.cases.keys().copied().collect();
                        match cur.tail {
                            RowTail::Infer(rv) => {
                                self.enforce_row_lacks_all(
                                    rv,
                                    labels,
                                    ctx,
                                    "variant tag",
                                    span,
                                    diagnostics,
                                );
                            }
                            RowTail::Param(tp) => {
                                for label in labels {
                                    if !ctx.param_lacks.get(&tp).is_some_and(|s| s.contains(&label))
                                    {
                                        diagnostics.push(
                                            Diagnostic::error(
                                                ErrorCode::E0311,
                                                format!(
                                                    "row parameter is not guaranteed to lack variant tag `{}`",
                                                    ctx.interner.resolve(label)
                                                ),
                                            )
                                            .with_primary_label(
                                                span,
                                                "missing lacks constraint on rigid row parameter",
                                            ),
                                        );
                                    }
                                }
                            }
                            RowTail::Closed | RowTail::Error => {}
                        }
                    }
                    None => throw = Some(flat_next),
                }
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

    /// Flatten linked effect variables in an [`EffectRow`].
    #[must_use]
    pub fn normalize_effect_row(&self, row: &EffectRow) -> EffectRow {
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
            match self.eff_vars.get(ev.0 as usize) {
                Some(EffVarState::Linked {
                    row: next,
                    pinned_with_ctx: ev_pinned,
                }) => {
                    pinned_with_ctx |= *ev_pinned || next.pinned_with_ctx;
                    if let Some(next_ask) = &next.ask {
                        let flat_next = self.normalize_record_row(next_ask);
                        match &mut ask {
                            Some(cur) => {
                                for (&k, &v) in &flat_next.fields {
                                    cur.fields.entry(k).or_insert(v);
                                }
                                if cur.tail == RowTail::Closed {
                                    cur.tail = flat_next.tail;
                                }
                            }
                            None => ask = Some(flat_next),
                        }
                    }
                    if let Some(next_throw) = &next.throw {
                        let flat_next = self.normalize_variant_row(next_throw);
                        match &mut throw {
                            Some(cur) => {
                                for (&k, &v) in &flat_next.cases {
                                    cur.cases.entry(k).or_insert(v);
                                }
                                if cur.tail == RowTail::Closed {
                                    cur.tail = flat_next.tail;
                                }
                            }
                            None => throw = Some(flat_next),
                        }
                    }
                    tail = next.tail;
                }
                Some(EffVarState::Unbound {
                    pinned_with_ctx: ev_pinned,
                    ..
                }) => {
                    pinned_with_ctx |= *ev_pinned;
                    break;
                }
                _ => break,
            }
        }
        EffectRow {
            ask,
            throw,
            tail,
            pinned_with_ctx,
        }
    }

    /// Add a lacks label to a row variable, following any existing link chain to its current
    /// unbound tail and reporting a conflict if the label is already present or reaches a
    /// rigid polymorphic row parameter tail.
    pub fn add_row_lacks(&mut self, var: RowVarId, label: Symbol) -> Result<(), RowLacksConflict> {
        let mut cur = var;
        let mut visited = fx_index_set();
        while visited.insert(cur) {
            match self.row_vars.get_mut(cur.0 as usize) {
                Some(RowVarState::Unbound { lacks, .. }) => {
                    lacks.insert(label);
                    return Ok(());
                }
                Some(RowVarState::LinkedRecord(rec)) => {
                    if rec.fields.contains_key(&label) {
                        return Err(RowLacksConflict::AlreadyPresent);
                    }
                    match rec.tail {
                        RowTail::Infer(next) => cur = next,
                        RowTail::Param(tp) => return Err(RowLacksConflict::ParamTail(tp)),
                        RowTail::Closed | RowTail::Error => return Ok(()),
                    }
                }
                Some(RowVarState::LinkedVariant(v)) => {
                    if v.cases.contains_key(&label) {
                        return Err(RowLacksConflict::AlreadyPresent);
                    }
                    match v.tail {
                        RowTail::Infer(next) => cur = next,
                        RowTail::Param(tp) => return Err(RowLacksConflict::ParamTail(tp)),
                        RowTail::Closed | RowTail::Error => return Ok(()),
                    }
                }
                None => return Ok(()),
            }
        }
        Ok(())
    }

    /// Inspect lacks labels on an unbound row variable.
    #[must_use]
    pub fn row_lacks(&self, var: RowVarId) -> FxIndexSet<Symbol> {
        match self.row_vars.get(var.0 as usize) {
            Some(RowVarState::Unbound { lacks, .. }) => lacks.clone(),
            _ => fx_index_set(),
        }
    }

    fn row_var_kind(&self, var: RowVarId) -> RowKind {
        match self.row_vars.get(var.0 as usize) {
            Some(RowVarState::Unbound { kind, .. }) => *kind,
            Some(RowVarState::LinkedVariant(_)) => RowKind::Variant,
            _ => RowKind::Record,
        }
    }

    /// Follow type inference links to the representative [`TyId`].
    #[must_use]
    pub fn resolve(&self, tys: &TyInterner, mut id: TyId) -> TyId {
        while let TyKind::Infer(v) = tys.get(id) {
            match self.ty_vars.get(v.0 as usize) {
                Some(TyVarState::Linked(next)) => id = *next,
                _ => break,
            }
        }
        id
    }

    /// Compute a depth-bounded structural canonical key with all inference links resolved.
    #[must_use]
    pub fn canonical_ty(&self, tys: &TyInterner, id: TyId, max_depth: u32) -> CanonTy {
        let mut truncated = false;
        self.canonical_ty_inner(tys, id, max_depth, &mut truncated)
    }

    /// Compute an exact (non-truncated) canonical key for specialization caches.
    /// Returns `None` if structural depth exceeds `max_depth` (preventing lossy cache collisions).
    #[must_use]
    pub fn canonical_ty_exact(
        &self,
        tys: &TyInterner,
        id: TyId,
        max_depth: u32,
    ) -> Option<CanonTy> {
        let mut truncated = false;
        let canon = self.canonical_ty_inner(tys, id, max_depth, &mut truncated);
        (!truncated).then_some(canon)
    }

    fn canonical_ty_inner(
        &self,
        tys: &TyInterner,
        id: TyId,
        max_depth: u32,
        truncated: &mut bool,
    ) -> CanonTy {
        if max_depth == 0 {
            *truncated = true;
            return CanonTy::DepthCap;
        }
        let id = self.resolve(tys, id);
        let next = max_depth - 1;
        match tys.get(id) {
            TyKind::Unit => CanonTy::Unit,
            TyKind::Never => CanonTy::Never,
            TyKind::Bool => CanonTy::Bool,
            TyKind::Int => CanonTy::Int,
            TyKind::Float => CanonTy::Float,
            TyKind::BigInt => CanonTy::BigInt,
            TyKind::String => CanonTy::String,
            TyKind::Tuple(elems) => CanonTy::Tuple(
                elems
                    .iter()
                    .map(|&e| self.canonical_ty_inner(tys, e, next, truncated))
                    .collect(),
            ),
            TyKind::Array(e) => {
                CanonTy::Array(Box::new(self.canonical_ty_inner(tys, *e, next, truncated)))
            }
            TyKind::Dict(k, v) => CanonTy::Dict(
                Box::new(self.canonical_ty_inner(tys, *k, next, truncated)),
                Box::new(self.canonical_ty_inner(tys, *v, next, truncated)),
            ),
            TyKind::Task { ok, err } => CanonTy::Task(
                Box::new(self.canonical_ty_inner(tys, *ok, next, truncated)),
                Box::new(self.canonical_ty_inner(tys, *err, next, truncated)),
            ),
            TyKind::Record(row) => {
                let flat = self.normalize_record_row(row);
                let mut fs: Vec<(Symbol, CanonTy)> = flat
                    .fields
                    .iter()
                    .map(|(&k, &v)| (k, self.canonical_ty_inner(tys, v, next, truncated)))
                    .collect();
                fs.sort_by_key(|(k, _)| *k);
                CanonTy::Record(fs, flat.tail)
            }
            TyKind::Variant(row) => {
                let flat = self.normalize_variant_row(row);
                let mut cs: Vec<(Symbol, Option<CanonTy>)> = flat
                    .cases
                    .iter()
                    .map(|(&k, &v)| {
                        (
                            k,
                            v.map(|t| self.canonical_ty_inner(tys, t, next, truncated)),
                        )
                    })
                    .collect();
                cs.sort_by_key(|(k, _)| *k);
                CanonTy::Variant(cs, flat.tail)
            }
            TyKind::Fn {
                is_async,
                params,
                ret,
                effects,
            } => {
                let eff = self.normalize_effect_row(effects);
                let ask_canon = eff.ask.as_ref().map(|r| {
                    let flat = self.normalize_record_row(r);
                    let mut fs: Vec<(Symbol, CanonTy)> = flat
                        .fields
                        .iter()
                        .map(|(&k, &v)| (k, self.canonical_ty_inner(tys, v, next, truncated)))
                        .collect();
                    fs.sort_by_key(|(k, _)| *k);
                    (fs, flat.tail)
                });
                let throw_canon = eff.throw.as_ref().map(|v| {
                    let flat = self.normalize_variant_row(v);
                    let mut cs: Vec<(Symbol, Option<CanonTy>)> = flat
                        .cases
                        .iter()
                        .map(|(&k, &p)| {
                            (
                                k,
                                p.map(|t| self.canonical_ty_inner(tys, t, next, truncated)),
                            )
                        })
                        .collect();
                    cs.sort_by_key(|(k, _)| *k);
                    (cs, flat.tail)
                });
                CanonTy::Fn(
                    *is_async,
                    params
                        .iter()
                        .map(|&p| self.canonical_ty_inner(tys, p, next, truncated))
                        .collect(),
                    Box::new(self.canonical_ty_inner(tys, *ret, next, truncated)),
                    ask_canon,
                    throw_canon,
                    eff.tail,
                    eff.pinned_with_ctx,
                )
            }
            TyKind::Opaque { def_id, args } => CanonTy::Opaque(
                *def_id,
                self.canonical_args_inner(tys, args, next, truncated),
            ),
            TyKind::Extern { def_id, args } => CanonTy::Extern(
                *def_id,
                self.canonical_args_inner(tys, args, next, truncated),
            ),
            TyKind::Alias { def_id, args } => CanonTy::Alias(
                *def_id,
                self.canonical_args_inner(tys, args, next, truncated),
            ),
            TyKind::Unknown => CanonTy::Unknown,
            TyKind::Param(tp) => CanonTy::Param(*tp),
            TyKind::Infer(v) => CanonTy::Infer(*v),
            TyKind::Error => CanonTy::Error,
        }
    }

    fn canonical_args_inner(
        &self,
        tys: &TyInterner,
        args: &[GenericArg],
        depth: u32,
        truncated: &mut bool,
    ) -> Vec<CanonArg> {
        args.iter()
            .map(|a| match a {
                GenericArg::Type(t) => {
                    CanonArg::Type(self.canonical_ty_inner(tys, *t, depth, truncated))
                }
                GenericArg::RecordRow(r) => {
                    let flat = self.normalize_record_row(r);
                    let mut fs: Vec<(Symbol, CanonTy)> = flat
                        .fields
                        .iter()
                        .map(|(&k, &v)| (k, self.canonical_ty_inner(tys, v, depth, truncated)))
                        .collect();
                    fs.sort_by_key(|(k, _)| *k);
                    CanonArg::RecordRow(fs, flat.tail)
                }
                GenericArg::VariantRow(v) => {
                    let flat = self.normalize_variant_row(v);
                    let mut cs: Vec<(Symbol, Option<CanonTy>)> = flat
                        .cases
                        .iter()
                        .map(|(&k, &p)| {
                            (
                                k,
                                p.map(|t| self.canonical_ty_inner(tys, t, depth, truncated)),
                            )
                        })
                        .collect();
                    cs.sort_by_key(|(k, _)| *k);
                    CanonArg::VariantRow(cs, flat.tail)
                }
                GenericArg::RowTail(t) => CanonArg::RowTail(*t),
            })
            .collect()
    }

    /// Flatten linked row variables in a [`RecordRow`] into a single normalized row.
    #[must_use]
    pub fn normalize_record_row(&self, row: &RecordRow) -> RecordRow {
        let mut fields = row.fields.clone();
        let mut tail = row.tail;
        let mut visited = fx_index_set();
        while let RowTail::Infer(v) = tail {
            if !visited.insert(v) {
                tail = RowTail::Error;
                break;
            }
            match self.row_vars.get(v.0 as usize) {
                Some(RowVarState::LinkedRecord(next)) => {
                    for (&k, &val) in &next.fields {
                        fields.entry(k).or_insert(val);
                    }
                    tail = next.tail;
                }
                _ => break,
            }
        }
        RecordRow { fields, tail }
    }

    /// Flatten linked row variables in a [`VariantRow`] into a single normalized row.
    #[must_use]
    pub fn normalize_variant_row(&self, row: &VariantRow) -> VariantRow {
        let mut cases = row.cases.clone();
        let mut tail = row.tail;
        let mut visited = fx_index_set();
        while let RowTail::Infer(v) = tail {
            if !visited.insert(v) {
                tail = RowTail::Error;
                break;
            }
            match self.row_vars.get(v.0 as usize) {
                Some(RowVarState::LinkedVariant(next)) => {
                    for (&tag, &payload) in &next.cases {
                        cases.entry(tag).or_insert(payload);
                    }
                    tail = next.tail;
                }
                _ => break,
            }
        }
        VariantRow { cases, tail }
    }

    /// Recursively normalize all nested type and row inference links inside `id`.
    pub fn normalize(&self, tys: &mut TyInterner, id: TyId) -> TyId {
        let mut seen = fx_index_set();
        self.normalize_inner(tys, id, &mut seen)
    }

    fn normalize_inner(&self, tys: &mut TyInterner, id: TyId, seen: &mut FxIndexSet<TyId>) -> TyId {
        let id = self.resolve(tys, id);
        if !seen.insert(id) {
            return id;
        }
        let out = match tys.get(id).clone() {
            TyKind::Tuple(elems) => {
                let norm: Vec<TyId> = elems
                    .into_iter()
                    .map(|e| self.normalize_inner(tys, e, seen))
                    .collect();
                tys.alloc(TyKind::Tuple(norm))
            }
            TyKind::Array(elem) => {
                let norm = self.normalize_inner(tys, elem, seen);
                tys.alloc(TyKind::Array(norm))
            }
            TyKind::Dict(k, v) => {
                let nk = self.normalize_inner(tys, k, seen);
                let nv = self.normalize_inner(tys, v, seen);
                tys.alloc(TyKind::Dict(nk, nv))
            }
            TyKind::Task { ok, err } => {
                let nok = self.normalize_inner(tys, ok, seen);
                let nerr = self.normalize_inner(tys, err, seen);
                tys.alloc(TyKind::Task { ok: nok, err: nerr })
            }
            TyKind::Record(row) => {
                let mut flat = self.normalize_record_row(&row);
                for val in flat.fields.values_mut() {
                    *val = self.normalize_inner(tys, *val, seen);
                }
                tys.alloc(TyKind::Record(flat))
            }
            TyKind::Variant(row) => {
                let mut flat = self.normalize_variant_row(&row);
                for payload in flat.cases.values_mut().flatten() {
                    *payload = self.normalize_inner(tys, *payload, seen);
                }
                tys.alloc(TyKind::Variant(flat))
            }
            TyKind::Fn {
                is_async,
                params,
                ret,
                effects,
            } => {
                let np: Vec<TyId> = params
                    .into_iter()
                    .map(|p| self.normalize_inner(tys, p, seen))
                    .collect();
                let nr = self.normalize_inner(tys, ret, seen);
                let mut neff = self.normalize_effect_row(&effects);
                if let Some(ask) = &mut neff.ask {
                    for val in ask.fields.values_mut() {
                        *val = self.normalize_inner(tys, *val, seen);
                    }
                }
                if let Some(throw) = &mut neff.throw {
                    for payload in throw.cases.values_mut().flatten() {
                        *payload = self.normalize_inner(tys, *payload, seen);
                    }
                }
                tys.alloc(TyKind::Fn {
                    is_async,
                    params: np,
                    ret: nr,
                    effects: neff,
                })
            }
            TyKind::Opaque { def_id, args } => {
                let nargs = self.normalize_args(tys, args, seen);
                tys.alloc(TyKind::Opaque {
                    def_id,
                    args: nargs,
                })
            }
            TyKind::Extern { def_id, args } => {
                let nargs = self.normalize_args(tys, args, seen);
                tys.alloc(TyKind::Extern {
                    def_id,
                    args: nargs,
                })
            }
            TyKind::Alias { def_id, args } => {
                let nargs = self.normalize_args(tys, args, seen);
                tys.alloc(TyKind::Alias {
                    def_id,
                    args: nargs,
                })
            }
            _ => id,
        };
        seen.shift_remove(&id);
        out
    }

    fn normalize_args(
        &self,
        tys: &mut TyInterner,
        args: Vec<GenericArg>,
        seen: &mut FxIndexSet<TyId>,
    ) -> Vec<GenericArg> {
        args.into_iter()
            .map(|a| match a {
                GenericArg::Type(t) => GenericArg::Type(self.normalize_inner(tys, t, seen)),
                GenericArg::RecordRow(r) => {
                    let mut flat = self.normalize_record_row(&r);
                    for val in flat.fields.values_mut() {
                        *val = self.normalize_inner(tys, *val, seen);
                    }
                    GenericArg::RecordRow(flat)
                }
                GenericArg::VariantRow(v) => {
                    let mut flat = self.normalize_variant_row(&v);
                    for p in flat.cases.values_mut().flatten() {
                        *p = self.normalize_inner(tys, *p, seen);
                    }
                    GenericArg::VariantRow(flat)
                }
                GenericArg::RowTail(tail) => match tail {
                    RowTail::Infer(rv) => match self.row_vars.get(rv.0 as usize) {
                        Some(RowVarState::LinkedRecord(_)) => {
                            let mut flat =
                                self.normalize_record_row(&RecordRow::open(fx_index_map(), tail));
                            for val in flat.fields.values_mut() {
                                *val = self.normalize_inner(tys, *val, seen);
                            }
                            if flat.fields.is_empty() {
                                GenericArg::RowTail(flat.tail)
                            } else {
                                GenericArg::RecordRow(flat)
                            }
                        }
                        Some(RowVarState::LinkedVariant(_)) => {
                            let mut flat =
                                self.normalize_variant_row(&VariantRow::open(fx_index_map(), tail));
                            for p in flat.cases.values_mut().flatten() {
                                *p = self.normalize_inner(tys, *p, seen);
                            }
                            if flat.cases.is_empty() {
                                GenericArg::RowTail(flat.tail)
                            } else {
                                GenericArg::VariantRow(flat)
                            }
                        }
                        _ => GenericArg::RowTail(tail),
                    },
                    other => GenericArg::RowTail(other),
                },
            })
            .collect()
    }

    fn occurs_ty(&self, tys: &TyInterner, needle: TyVarId, ty: TyId) -> bool {
        let mut seen = fx_index_set();
        self.occurs_ty_inner(tys, needle, ty, &mut seen)
    }

    fn occurs_ty_inner(
        &self,
        tys: &TyInterner,
        needle: TyVarId,
        ty: TyId,
        seen: &mut FxIndexSet<TyId>,
    ) -> bool {
        let ty = self.resolve(tys, ty);
        if !seen.insert(ty) {
            return false;
        }
        match tys.get(ty) {
            TyKind::Infer(v) => *v == needle,
            TyKind::Tuple(elems) => elems
                .iter()
                .any(|&e| self.occurs_ty_inner(tys, needle, e, seen)),
            TyKind::Array(elem) => self.occurs_ty_inner(tys, needle, *elem, seen),
            TyKind::Dict(k, v) => {
                self.occurs_ty_inner(tys, needle, *k, seen)
                    || self.occurs_ty_inner(tys, needle, *v, seen)
            }
            TyKind::Task { ok, err } => {
                self.occurs_ty_inner(tys, needle, *ok, seen)
                    || self.occurs_ty_inner(tys, needle, *err, seen)
            }
            TyKind::Record(row) => {
                let flat = self.normalize_record_row(row);
                flat.fields
                    .values()
                    .any(|&v| self.occurs_ty_inner(tys, needle, v, seen))
            }
            TyKind::Variant(row) => {
                let flat = self.normalize_variant_row(row);
                flat.cases
                    .values()
                    .flatten()
                    .any(|&v| self.occurs_ty_inner(tys, needle, v, seen))
            }
            TyKind::Fn {
                params,
                ret,
                effects,
                ..
            } => {
                let eff = self.normalize_effect_row(effects);
                let in_ask = eff.ask.as_ref().is_some_and(|r| {
                    self.normalize_record_row(r)
                        .fields
                        .values()
                        .any(|&v| self.occurs_ty_inner(tys, needle, v, seen))
                });
                let in_throw = eff.throw.as_ref().is_some_and(|v| {
                    self.normalize_variant_row(v)
                        .cases
                        .values()
                        .flatten()
                        .any(|&p| self.occurs_ty_inner(tys, needle, p, seen))
                });
                params
                    .iter()
                    .any(|&p| self.occurs_ty_inner(tys, needle, p, seen))
                    || self.occurs_ty_inner(tys, needle, *ret, seen)
                    || in_ask
                    || in_throw
            }
            TyKind::Opaque { args, .. }
            | TyKind::Extern { args, .. }
            | TyKind::Alias { args, .. } => args.iter().any(|a| match a {
                GenericArg::Type(t) => self.occurs_ty_inner(tys, needle, *t, seen),
                GenericArg::RecordRow(r) => self
                    .normalize_record_row(r)
                    .fields
                    .values()
                    .any(|&v| self.occurs_ty_inner(tys, needle, v, seen)),
                GenericArg::VariantRow(v) => self
                    .normalize_variant_row(v)
                    .cases
                    .values()
                    .flatten()
                    .any(|&p| self.occurs_ty_inner(tys, needle, p, seen)),
                GenericArg::RowTail(tail) => {
                    if let RowTail::Infer(rv) = tail {
                        match self.row_vars.get(rv.0 as usize) {
                            Some(RowVarState::LinkedRecord(_)) => self
                                .normalize_record_row(&RecordRow::open(fx_index_map(), *tail))
                                .fields
                                .values()
                                .any(|&v| self.occurs_ty_inner(tys, needle, v, seen)),
                            Some(RowVarState::LinkedVariant(_)) => self
                                .normalize_variant_row(&VariantRow::open(fx_index_map(), *tail))
                                .cases
                                .values()
                                .flatten()
                                .any(|&p| self.occurs_ty_inner(tys, needle, p, seen)),
                            _ => false,
                        }
                    } else {
                        false
                    }
                }
            }),
            _ => false,
        }
    }

    fn occurs_row(&self, tys: &TyInterner, needle: RowVarId, ty: TyId) -> bool {
        let mut seen = fx_index_set();
        self.occurs_row_inner(tys, needle, ty, &mut seen)
    }

    fn occurs_eff_in_row(&self, tys: &TyInterner, needle: EffVarId, row: &EffectRow) -> bool {
        let mut seen_tys = fx_index_set();
        let mut seen_effs = fx_index_set();
        self.occurs_eff_in_effect_row(tys, needle, row, &mut seen_tys, &mut seen_effs)
    }

    fn occurs_eff_in_effect_row(
        &self,
        tys: &TyInterner,
        needle: EffVarId,
        row: &EffectRow,
        seen_tys: &mut FxIndexSet<TyId>,
        seen_effs: &mut FxIndexSet<EffVarId>,
    ) -> bool {
        let norm = self.normalize_effect_row(row);
        if norm.tail == EffectTail::Infer(needle) {
            return true;
        }
        if let EffectTail::Infer(ev) = norm.tail
            && seen_effs.insert(ev)
            && let Some(EffVarState::Linked { row: linked, .. }) = self.eff_vars.get(ev.0 as usize)
            && self.occurs_eff_in_effect_row(tys, needle, linked, seen_tys, seen_effs)
        {
            return true;
        }
        if let Some(ask) = &norm.ask {
            let flat = self.normalize_record_row(ask);
            if flat
                .fields
                .values()
                .any(|&v| self.occurs_eff_in_ty(tys, needle, v, seen_tys, seen_effs))
            {
                return true;
            }
        }
        if let Some(throw) = &norm.throw {
            let flat = self.normalize_variant_row(throw);
            if flat
                .cases
                .values()
                .flatten()
                .any(|&p| self.occurs_eff_in_ty(tys, needle, p, seen_tys, seen_effs))
            {
                return true;
            }
        }
        false
    }

    fn occurs_eff_in_ty(
        &self,
        tys: &TyInterner,
        needle: EffVarId,
        ty: TyId,
        seen_tys: &mut FxIndexSet<TyId>,
        seen_effs: &mut FxIndexSet<EffVarId>,
    ) -> bool {
        let ty = self.resolve(tys, ty);
        if !seen_tys.insert(ty) {
            return false;
        }
        match tys.get(ty) {
            TyKind::Tuple(elems) => elems
                .iter()
                .any(|&e| self.occurs_eff_in_ty(tys, needle, e, seen_tys, seen_effs)),
            TyKind::Array(elem) => self.occurs_eff_in_ty(tys, needle, *elem, seen_tys, seen_effs),
            TyKind::Dict(k, v) => {
                self.occurs_eff_in_ty(tys, needle, *k, seen_tys, seen_effs)
                    || self.occurs_eff_in_ty(tys, needle, *v, seen_tys, seen_effs)
            }
            TyKind::Task { ok, err } => {
                self.occurs_eff_in_ty(tys, needle, *ok, seen_tys, seen_effs)
                    || self.occurs_eff_in_ty(tys, needle, *err, seen_tys, seen_effs)
            }
            TyKind::Record(row) => {
                let flat = self.normalize_record_row(row);
                flat.fields
                    .values()
                    .any(|&v| self.occurs_eff_in_ty(tys, needle, v, seen_tys, seen_effs))
            }
            TyKind::Variant(row) => {
                let flat = self.normalize_variant_row(row);
                flat.cases
                    .values()
                    .flatten()
                    .any(|&p| self.occurs_eff_in_ty(tys, needle, p, seen_tys, seen_effs))
            }
            TyKind::Fn {
                params,
                ret,
                effects,
                ..
            } => {
                params
                    .iter()
                    .any(|&p| self.occurs_eff_in_ty(tys, needle, p, seen_tys, seen_effs))
                    || self.occurs_eff_in_ty(tys, needle, *ret, seen_tys, seen_effs)
                    || self.occurs_eff_in_effect_row(tys, needle, effects, seen_tys, seen_effs)
            }
            TyKind::Opaque { args, .. }
            | TyKind::Extern { args, .. }
            | TyKind::Alias { args, .. } => args.iter().any(|a| match a {
                GenericArg::Type(t) => self.occurs_eff_in_ty(tys, needle, *t, seen_tys, seen_effs),
                GenericArg::RecordRow(r) => {
                    let flat = self.normalize_record_row(r);
                    flat.fields
                        .values()
                        .any(|&v| self.occurs_eff_in_ty(tys, needle, v, seen_tys, seen_effs))
                }
                GenericArg::VariantRow(v) => {
                    let flat = self.normalize_variant_row(v);
                    flat.cases
                        .values()
                        .flatten()
                        .any(|&p| self.occurs_eff_in_ty(tys, needle, p, seen_tys, seen_effs))
                }
                GenericArg::RowTail(RowTail::Infer(rv)) => match self.row_vars.get(rv.0 as usize) {
                    Some(RowVarState::LinkedRecord(r)) => {
                        let flat = self.normalize_record_row(r);
                        flat.fields
                            .values()
                            .any(|&v| self.occurs_eff_in_ty(tys, needle, v, seen_tys, seen_effs))
                    }
                    Some(RowVarState::LinkedVariant(v)) => {
                        let flat = self.normalize_variant_row(v);
                        flat.cases
                            .values()
                            .flatten()
                            .any(|&p| self.occurs_eff_in_ty(tys, needle, p, seen_tys, seen_effs))
                    }
                    _ => false,
                },
                GenericArg::RowTail(_) => false,
            }),
            _ => false,
        }
    }

    fn occurs_row_inner(
        &self,
        tys: &TyInterner,
        needle: RowVarId,
        ty: TyId,
        seen: &mut FxIndexSet<TyId>,
    ) -> bool {
        let ty = self.resolve(tys, ty);
        if !seen.insert(ty) {
            return false;
        }
        match tys.get(ty) {
            TyKind::Tuple(elems) => elems
                .iter()
                .any(|&e| self.occurs_row_inner(tys, needle, e, seen)),
            TyKind::Array(elem) => self.occurs_row_inner(tys, needle, *elem, seen),
            TyKind::Dict(k, v) => {
                self.occurs_row_inner(tys, needle, *k, seen)
                    || self.occurs_row_inner(tys, needle, *v, seen)
            }
            TyKind::Task { ok, err } => {
                self.occurs_row_inner(tys, needle, *ok, seen)
                    || self.occurs_row_inner(tys, needle, *err, seen)
            }
            TyKind::Record(row) => {
                let flat = self.normalize_record_row(row);
                flat.tail == RowTail::Infer(needle)
                    || flat
                        .fields
                        .values()
                        .any(|&v| self.occurs_row_inner(tys, needle, v, seen))
            }
            TyKind::Variant(row) => {
                let flat = self.normalize_variant_row(row);
                flat.tail == RowTail::Infer(needle)
                    || flat
                        .cases
                        .values()
                        .flatten()
                        .any(|&v| self.occurs_row_inner(tys, needle, v, seen))
            }
            TyKind::Fn {
                params,
                ret,
                effects,
                ..
            } => {
                let eff = self.normalize_effect_row(effects);
                let in_ask = eff.ask.as_ref().is_some_and(|r| {
                    let flat = self.normalize_record_row(r);
                    flat.tail == RowTail::Infer(needle)
                        || flat
                            .fields
                            .values()
                            .any(|&v| self.occurs_row_inner(tys, needle, v, seen))
                });
                let in_throw = eff.throw.as_ref().is_some_and(|v| {
                    let flat = self.normalize_variant_row(v);
                    flat.tail == RowTail::Infer(needle)
                        || flat
                            .cases
                            .values()
                            .flatten()
                            .any(|&p| self.occurs_row_inner(tys, needle, p, seen))
                });
                params
                    .iter()
                    .any(|&p| self.occurs_row_inner(tys, needle, p, seen))
                    || self.occurs_row_inner(tys, needle, *ret, seen)
                    || in_ask
                    || in_throw
            }
            TyKind::Opaque { args, .. }
            | TyKind::Extern { args, .. }
            | TyKind::Alias { args, .. } => args.iter().any(|a| match a {
                GenericArg::Type(t) => self.occurs_row_inner(tys, needle, *t, seen),
                GenericArg::RecordRow(r) => {
                    let flat = self.normalize_record_row(r);
                    flat.tail == RowTail::Infer(needle)
                        || flat
                            .fields
                            .values()
                            .any(|&v| self.occurs_row_inner(tys, needle, v, seen))
                }
                GenericArg::VariantRow(v) => {
                    let flat = self.normalize_variant_row(v);
                    flat.tail == RowTail::Infer(needle)
                        || flat
                            .cases
                            .values()
                            .flatten()
                            .any(|&p| self.occurs_row_inner(tys, needle, p, seen))
                }
                GenericArg::RowTail(tail) => {
                    if *tail == RowTail::Infer(needle) {
                        true
                    } else if let RowTail::Infer(rv) = tail {
                        match self.row_vars.get(rv.0 as usize) {
                            Some(RowVarState::LinkedRecord(_)) => {
                                let flat = self
                                    .normalize_record_row(&RecordRow::open(fx_index_map(), *tail));
                                flat.tail == RowTail::Infer(needle)
                                    || flat
                                        .fields
                                        .values()
                                        .any(|&v| self.occurs_row_inner(tys, needle, v, seen))
                            }
                            Some(RowVarState::LinkedVariant(_)) => {
                                let flat = self.normalize_variant_row(&VariantRow::open(
                                    fx_index_map(),
                                    *tail,
                                ));
                                flat.tail == RowTail::Infer(needle)
                                    || flat
                                        .cases
                                        .values()
                                        .flatten()
                                        .any(|&p| self.occurs_row_inner(tys, needle, p, seen))
                            }
                            _ => false,
                        }
                    } else {
                        false
                    }
                }
            }),
            _ => false,
        }
    }

    /// Unify `expected` and `actual`, emitting structured diagnostics on mismatch.
    pub fn unify(
        &mut self,
        tys: &mut TyInterner,
        ctx: UnifyCtx<'_>,
        expected: TyId,
        actual: TyId,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let interner = ctx.interner;
        let a = self.resolve(tys, expected);
        let b = self.resolve(tys, actual);
        if a == b {
            return;
        }

        // Error poisoning
        if matches!(tys.get(a), TyKind::Error) || matches!(tys.get(b), TyKind::Error) {
            return;
        }

        // Unfold `TyKind::Alias` lazily (1 step) with exact canonical coinductive guard + depth cap
        if let TyKind::Alias { def_id, args } = tys.get(a).clone()
            && let Some(info) = tys.alias_defs.get(&def_id).cloned()
        {
            if let Some(pair) = self.try_enter_coinductive_pair(tys, a, b, span, diagnostics) {
                self.unfold_depth += 1;
                let expanded = tys.substitute(info.target, &info.type_params, &args);
                self.unify(tys, ctx, expanded, b, span, diagnostics);
                self.unfold_depth -= 1;
                self.active_pairs.shift_remove(&*pair);
            }
            return;
        }
        if let TyKind::Alias { def_id, args } = tys.get(b).clone()
            && let Some(info) = tys.alias_defs.get(&def_id).cloned()
        {
            if let Some(pair) = self.try_enter_coinductive_pair(tys, a, b, span, diagnostics) {
                self.unfold_depth += 1;
                let expanded = tys.substitute(info.target, &info.type_params, &args);
                self.unify(tys, ctx, a, expanded, span, diagnostics);
                self.unfold_depth -= 1;
                self.active_pairs.shift_remove(&*pair);
            }
            return;
        }

        // Bind inference variables before transparent `opaque type` expansion so generic/comptime
        // calls inside an opaque type's defining module preserve nominal opaque identity (e.g. for
        // `Type::isOpaque` and `Json::encode`/`toJson`).
        if let TyKind::Infer(v) = tys.get(a).clone() {
            if self.occurs_ty(tys, v, b) {
                diagnostics.push(
                    Diagnostic::error(ErrorCode::E0302, "infinite type detected (occurs check)")
                        .with_primary_label(span, "cyclic type inference"),
                );
            } else {
                self.ty_vars[v.0 as usize] = TyVarState::Linked(b);
            }
            return;
        }
        if let TyKind::Infer(v) = tys.get(b).clone() {
            if self.occurs_ty(tys, v, a) {
                diagnostics.push(
                    Diagnostic::error(ErrorCode::E0302, "infinite type detected (occurs check)")
                        .with_primary_label(span, "cyclic type inference"),
                );
            } else {
                self.ty_vars[v.0 as usize] = TyVarState::Linked(a);
            }
            return;
        }

        // Transparent opaque expansion inside defining module or descendant inline `mod`
        // (with exact coinductive pair guard + depth cap for recursive opaque types)
        if let TyKind::Opaque { def_id, args } = tys.get(a).clone()
            && let Some(info) = tys.opaque_defs.get(&def_id).cloned()
            && ctx.transparent_scopes.contains(&info.owner)
        {
            if let Some(pair) = self.try_enter_coinductive_pair(tys, a, b, span, diagnostics) {
                self.unfold_depth += 1;
                let expanded = tys.substitute(info.underlying, &info.type_params, &args);
                self.unify(tys, ctx, expanded, b, span, diagnostics);
                self.unfold_depth -= 1;
                self.active_pairs.shift_remove(&*pair);
            }
            return;
        }
        if let TyKind::Opaque { def_id, args } = tys.get(b).clone()
            && let Some(info) = tys.opaque_defs.get(&def_id).cloned()
            && ctx.transparent_scopes.contains(&info.owner)
        {
            if let Some(pair) = self.try_enter_coinductive_pair(tys, a, b, span, diagnostics) {
                self.unfold_depth += 1;
                let expanded = tys.substitute(info.underlying, &info.type_params, &args);
                self.unify(tys, ctx, a, expanded, span, diagnostics);
                self.unfold_depth -= 1;
                self.active_pairs.shift_remove(&*pair);
            }
            return;
        }

        match (tys.get(a).clone(), tys.get(b).clone()) {
            (TyKind::Unit, TyKind::Unit)
            | (TyKind::Never, TyKind::Never)
            | (TyKind::Bool, TyKind::Bool)
            | (TyKind::Int, TyKind::Int)
            | (TyKind::Float, TyKind::Float)
            | (TyKind::BigInt, TyKind::BigInt)
            | (TyKind::String, TyKind::String)
            | (TyKind::Unknown, TyKind::Unknown) => {}
            // `Never` is equivalent to the empty closed variant `[]` (and closes an empty open `[..?v]`)
            (TyKind::Never, TyKind::Variant(v)) | (TyKind::Variant(v), TyKind::Never) => {
                let flat = self.normalize_variant_row(&v);
                if flat.cases.is_empty() && flat.tail == RowTail::Closed {
                    // exact match
                } else if flat.cases.is_empty()
                    && let RowTail::Infer(rv) = flat.tail
                {
                    self.row_vars[rv.0 as usize] =
                        RowVarState::LinkedVariant(VariantRow::closed(fx_index_map()));
                } else {
                    self.emit_mismatch(tys, interner, a, b, span, diagnostics);
                }
            }
            (TyKind::Param(p1), TyKind::Param(p2)) if p1 == p2 => {}
            (
                TyKind::Opaque {
                    def_id: d1,
                    args: a1,
                },
                TyKind::Opaque {
                    def_id: d2,
                    args: a2,
                },
            ) if d1 == d2 && a1.len() == a2.len() => {
                self.container_depth += 1;
                for (x1, x2) in a1.into_iter().zip(a2) {
                    self.unify_generic_arg(tys, ctx, x1, x2, span, diagnostics);
                }
                self.container_depth -= 1;
            }
            (TyKind::Opaque { def_id, .. }, _) | (_, TyKind::Opaque { def_id, .. }) => {
                let opaque_name = tys
                    .opaque_defs
                    .get(&def_id)
                    .map(|i| interner.resolve(i.name).to_owned())
                    .unwrap_or_else(|| format!("opaque#{}", def_id.0));
                let exp_str = tys.display(a, interner);
                let act_str = tys.display(b, interner);
                diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0320,
                        format!(
                            "opaque type `{opaque_name}` cannot be unified across module boundary (expected `{exp_str}`, found `{act_str}`)"
                        ),
                    )
                    .with_primary_label(span, "opaque type mismatch outside defining module")
                    .with_note("use public functions exported by the defining module to construct or inspect this opaque type"),
                );
            }
            (
                TyKind::Extern {
                    def_id: d1,
                    args: a1,
                },
                TyKind::Extern {
                    def_id: d2,
                    args: a2,
                },
            ) if d1 == d2 && a1.len() == a2.len() => {
                self.container_depth += 1;
                for (x1, x2) in a1.into_iter().zip(a2) {
                    self.unify_generic_arg(tys, ctx, x1, x2, span, diagnostics);
                }
                self.container_depth -= 1;
            }
            (TyKind::Array(e1), TyKind::Array(e2)) => {
                self.container_depth += 1;
                self.unify(tys, ctx, e1, e2, span, diagnostics);
                self.container_depth -= 1;
            }
            (TyKind::Dict(k1, v1), TyKind::Dict(k2, v2)) => {
                self.container_depth += 1;
                self.unify(tys, ctx, k1, k2, span, diagnostics);
                self.unify(tys, ctx, v1, v2, span, diagnostics);
                self.container_depth -= 1;
            }
            (TyKind::Task { ok: o1, err: e1 }, TyKind::Task { ok: o2, err: e2 }) => {
                self.container_depth += 1;
                self.unify(tys, ctx, o1, o2, span, diagnostics);
                self.unify(tys, ctx, e1, e2, span, diagnostics);
                self.container_depth -= 1;
            }
            (TyKind::Tuple(t1), TyKind::Tuple(t2)) if t1.len() == t2.len() => {
                self.container_depth += 1;
                for (e1, e2) in t1.into_iter().zip(t2) {
                    self.unify(tys, ctx, e1, e2, span, diagnostics);
                }
                self.container_depth -= 1;
            }
            (TyKind::Record(r1), TyKind::Record(r2)) => {
                self.container_depth += 1;
                self.unify_record_rows(tys, ctx, &r1, &r2, span, diagnostics);
                self.container_depth -= 1;
            }
            (TyKind::Variant(v1), TyKind::Variant(v2)) => {
                self.container_depth += 1;
                self.unify_variant_rows(tys, ctx, &v1, &v2, span, diagnostics);
                self.container_depth -= 1;
            }
            (
                TyKind::Fn {
                    is_async: a1,
                    params: p1,
                    ret: r1,
                    effects: e1,
                },
                TyKind::Fn {
                    is_async: a2,
                    params: p2,
                    ret: r2,
                    effects: e2,
                },
            ) if a1 == a2 && p1.len() == p2.len() => {
                // Inside an existing compound container (Record/Tuple/Array/Variant/etc.) or
                // deeply nested function (`fn_depth >= 2`), `Pure` vs `WithCtx` function ABI
                // cannot be silently adapted in place.
                if self.container_depth > 0 || self.fn_depth >= 2 {
                    let e1_norm = self.normalize_effect_row(&e1);
                    let e2_norm = self.normalize_effect_row(&e2);
                    if self.is_effect_row_abi_committed(&e1_norm)
                        && self.is_effect_row_abi_committed(&e2_norm)
                        && self.effect_row_abi(&e1_norm) != self.effect_row_abi(&e2_norm)
                    {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0401,
                                "cannot coerce function Effect ABI (`Pure` vs `Ask`/`..E`) inside an existing compound or deeply nested function value",
                            )
                            .with_primary_label(span, "incompatible function ABI")
                            .with_note("construct the container/closure inline or wrap the function in a closure"),
                        );
                    }
                }
                self.fn_depth += 1;
                // Contravariant parameters (`expected_param <: actual_param`)
                for (x1, x2) in p1.into_iter().zip(p2) {
                    self.unify(tys, ctx, x2, x1, span, diagnostics);
                }
                // Covariant return type
                self.unify(tys, ctx, r1, r2, span, diagnostics);
                self.fn_depth -= 1;
                // Covariant effect row (`actual ⊆ expected`)
                self.unify_effect_rows(tys, ctx, &e1, &e2, span, diagnostics);
            }
            _ => {
                self.emit_mismatch(tys, interner, a, b, span, diagnostics);
            }
        }
    }

    fn try_enter_coinductive_pair(
        &mut self,
        tys: &TyInterner,
        a: TyId,
        b: TyId,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<Box<(CanonTy, CanonTy)>> {
        const COINDUCTIVE_EXACT_DEPTH: u32 = 64;
        if self.unfold_depth >= MAX_UNFOLD_DEPTH {
            diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0330,
                    "recursive type expansion exceeded maximum depth",
                )
                .with_primary_label(span, "non-regular or overly deep recursive type"),
            );
            return None;
        }
        let (Some(ca), Some(cb)) = (
            self.canonical_ty_exact(tys, a, COINDUCTIVE_EXACT_DEPTH),
            self.canonical_ty_exact(tys, b, COINDUCTIVE_EXACT_DEPTH),
        ) else {
            diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0330,
                    "recursive type exceeded maximum structural depth during unification",
                )
                .with_primary_label(span, "type too deeply nested for coinductive unification"),
            );
            return None;
        };
        let pair = (ca, cb);
        // Directional check ONLY (`actual <: expected` is asymmetric for contravariant fn params!)
        if self.active_pairs.contains(&pair) {
            return None;
        }
        self.active_pairs.insert(pair.clone());
        Some(Box::new(pair))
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
        let interner = ctx.interner;
        let exp = self.normalize_and_validate_effect_row(tys, ctx, raw_exp, span, diagnostics);
        let act = self.normalize_and_validate_effect_row(tys, ctx, raw_act, span, diagnostics);

        if matches!(exp.tail, EffectTail::Error) || matches!(act.tail, EffectTail::Error) {
            return;
        }

        let exp_tail_allows_throw =
            matches!(exp.tail, EffectTail::Infer(ev) if !self.is_eff_var_no_throw(ev));

        // Pure inference variable absorbs the concrete/polymorphic effect row directly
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

        let mut extra_ask_present = false;
        let mut extra_ask_fields: FxIndexMap<Symbol, TyId> = fx_index_map();
        let mut extra_ask_tail: RowTail = RowTail::Closed;
        let mut extra_throw_cases: FxIndexMap<Symbol, Option<TyId>> = fx_index_map();
        let mut extra_throw_tail: RowTail = RowTail::Closed;

        // Ask compatibility: every field & open tail required by `act.ask` must be allowed by `exp.ask` (or `exp.tail`)
        match (&exp.ask, &act.ask) {
            (_, None) => {}
            (Some(er), Some(ar)) => {
                let mut er_flat = self.normalize_record_row(er);
                let mut ar_flat = self.normalize_record_row(ar);
                let mut unified_keys = fx_index_set();
                loop {
                    let mut common: Vec<(TyId, TyId)> = Vec::new();
                    for (&k, &act_ty) in &ar_flat.fields {
                        if let Some(&exp_ty) = er_flat.fields.get(&k)
                            && unified_keys.insert(k)
                        {
                            common.push((act_ty, exp_ty));
                        }
                    }
                    for (act_ty, exp_ty) in common {
                        // `Ask` fields are contravariant inputs stored inside `$ctx` (no ABI adapter).
                        self.container_depth += 1;
                        self.unify(tys, ctx, act_ty, exp_ty, span, diagnostics);
                        self.container_depth -= 1;
                    }
                    let next_er = self.normalize_record_row(&er_flat);
                    let next_ar = self.normalize_record_row(&ar_flat);
                    let changed = next_er.tail != er_flat.tail
                        || next_ar.tail != ar_flat.tail
                        || next_er.fields.len() != er_flat.fields.len()
                        || next_ar.fields.len() != ar_flat.fields.len();
                    er_flat = next_er;
                    ar_flat = next_ar;
                    if !changed {
                        break;
                    }
                }
                let mut missing_ask: FxIndexMap<Symbol, TyId> = fx_index_map();
                for (&k, &act_ty) in &ar_flat.fields {
                    if er_flat.fields.contains_key(&k) {
                        continue;
                    }
                    if matches!(er_flat.tail, RowTail::Infer(_)) {
                        missing_ask.insert(k, act_ty);
                    } else if matches!(exp.tail, EffectTail::Infer(_)) {
                        extra_ask_fields.insert(k, act_ty);
                    } else {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0401,
                                format!(
                                    "function requires undeclared `Ask` field `{}`",
                                    interner.resolve(k)
                                ),
                            )
                            .with_primary_label(span, "incompatible `Ask` effect"),
                        );
                    }
                }
                match er_flat.tail {
                    RowTail::Infer(er_rv) => {
                        let ok_lacks = self.check_lacks(
                            er_rv,
                            missing_ask.keys().copied(),
                            interner,
                            "field",
                            span,
                            diagnostics,
                        );
                        let occurs = missing_ask
                            .values()
                            .any(|&t| self.occurs_row(tys, er_rv, t));
                        if occurs {
                            diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0302,
                                    "infinite `Ask` record row detected (occurs check)",
                                )
                                .with_primary_label(span, "cyclic `Ask` row"),
                            );
                        } else if ok_lacks {
                            match ar_flat.tail {
                                RowTail::Closed | RowTail::Error => {
                                    if !missing_ask.is_empty() {
                                        let mut next_lacks = self.row_lacks(er_rv);
                                        next_lacks.extend(missing_ask.keys().copied());
                                        let next_rv =
                                            self.fresh_row_var(RowKind::Record, next_lacks);
                                        self.row_vars[er_rv.0 as usize] =
                                            RowVarState::LinkedRecord(RecordRow {
                                                fields: missing_ask,
                                                tail: RowTail::Infer(next_rv),
                                            });
                                    }
                                }
                                RowTail::Param(p) => {
                                    if self.check_param_lacks(
                                        er_rv,
                                        p,
                                        ctx.param_lacks,
                                        interner,
                                        "field",
                                        span,
                                        diagnostics,
                                    ) {
                                        self.row_vars[er_rv.0 as usize] =
                                            RowVarState::LinkedRecord(RecordRow {
                                                fields: missing_ask,
                                                tail: RowTail::Param(p),
                                            });
                                    }
                                }
                                RowTail::Infer(ar_rv) => {
                                    if ar_rv == er_rv {
                                        if !missing_ask.is_empty() {
                                            diagnostics.push(
                                                Diagnostic::error(
                                                    ErrorCode::E0302,
                                                    "infinite `Ask` record row detected (occurs check)",
                                                )
                                                .with_primary_label(span, "cyclic `Ask` row"),
                                            );
                                        }
                                    } else {
                                        let mut merged_lacks = self.row_lacks(er_rv);
                                        merged_lacks.extend(self.row_lacks(ar_rv));
                                        merged_lacks.extend(missing_ask.keys().copied());
                                        let shared_rv =
                                            self.fresh_row_var(RowKind::Record, merged_lacks);
                                        self.row_vars[er_rv.0 as usize] =
                                            RowVarState::LinkedRecord(RecordRow {
                                                fields: missing_ask,
                                                tail: RowTail::Infer(shared_rv),
                                            });
                                        self.row_vars[ar_rv.0 as usize] =
                                            RowVarState::LinkedRecord(RecordRow {
                                                fields: fx_index_map(),
                                                tail: RowTail::Infer(shared_rv),
                                            });
                                    }
                                }
                            }
                        }
                    }
                    _ => match ar_flat.tail {
                        RowTail::Closed | RowTail::Error => {}
                        RowTail::Param(p) => {
                            if er_flat.tail == RowTail::Param(p) {
                                // exact open row match
                            } else if matches!(exp.tail, EffectTail::Infer(_)) {
                                extra_ask_tail = RowTail::Param(p);
                            } else {
                                diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0401,
                                        "function requires open `Ask` row not allowed by expected signature",
                                    )
                                    .with_primary_label(span, "incompatible open `Ask` row"),
                                );
                            }
                        }
                        RowTail::Infer(rv) => {
                            if matches!(exp.tail, EffectTail::Infer(_)) {
                                extra_ask_tail = RowTail::Infer(rv);
                            } else if let RowTail::Param(p) = er_flat.tail {
                                if self.check_param_lacks(
                                    rv,
                                    p,
                                    ctx.param_lacks,
                                    interner,
                                    "field",
                                    span,
                                    diagnostics,
                                ) {
                                    self.row_vars[rv.0 as usize] =
                                        RowVarState::LinkedRecord(RecordRow {
                                            fields: fx_index_map(),
                                            tail: RowTail::Param(p),
                                        });
                                }
                            } else if er_flat.tail == RowTail::Closed {
                                self.close_record_row_var(rv);
                            }
                        }
                    },
                }
            }
            (None, Some(ar)) => {
                let ar_flat = self.normalize_record_row(ar);
                if matches!(exp.tail, EffectTail::Infer(_)) {
                    extra_ask_present = true;
                    for (&k, &v) in &ar_flat.fields {
                        extra_ask_fields.insert(k, v);
                    }
                    extra_ask_tail = ar_flat.tail;
                } else {
                    for &k in ar_flat.fields.keys() {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0401,
                                format!(
                                    "function requires `Ask` field `{}`, but expected pure function",
                                    interner.resolve(k)
                                ),
                            )
                            .with_primary_label(span, "unexpected `Ask` effect"),
                        );
                    }
                    if ar_flat.fields.is_empty()
                        && matches!(ar_flat.tail, RowTail::Closed | RowTail::Infer(_))
                    {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0401,
                                "function requires `Ask<{}>` context, but expected pure function",
                            )
                            .with_primary_label(span, "unexpected `Ask<{}>` effect"),
                        );
                    }
                    match ar_flat.tail {
                        RowTail::Param(_) => {
                            diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0401,
                                    "function requires polymorphic `Ask` row where pure function is expected",
                                )
                                .with_primary_label(span, "unexpected open `Ask` effect"),
                            );
                        }
                        RowTail::Infer(rv) => {
                            self.close_record_row_var(rv);
                        }
                        RowTail::Closed | RowTail::Error => {}
                    }
                }
            }
        }

        // Throw compatibility: every tag & open tail thrown by `act.throw` must be allowed by `exp.throw` (or `exp.tail`)
        match (&exp.throw, &act.throw) {
            (_, None) => {}
            (Some(ev), Some(av)) => {
                let mut ev_flat = self.normalize_variant_row(ev);
                let mut av_flat = self.normalize_variant_row(av);
                let mut unified_tags = fx_index_set();
                loop {
                    let mut common: Vec<(Symbol, Option<TyId>, Option<TyId>)> = Vec::new();
                    for (&tag, &act_p) in &av_flat.cases {
                        if let Some(&exp_p) = ev_flat.cases.get(&tag)
                            && unified_tags.insert(tag)
                        {
                            common.push((tag, exp_p, act_p));
                        }
                    }
                    for (tag, exp_p, act_p) in common {
                        match (exp_p, act_p) {
                            (Some(t1), Some(t2)) => {
                                self.container_depth += 1;
                                self.unify(tys, ctx, t1, t2, span, diagnostics);
                                self.container_depth -= 1;
                            }
                            (None, None) => {}
                            _ => {
                                diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0312,
                                        format!(
                                            "thrown variant `#{}` payload mismatch",
                                            interner.resolve(tag)
                                        ),
                                    )
                                    .with_primary_label(span, "payload mismatch"),
                                );
                            }
                        }
                    }
                    let next_ev = self.normalize_variant_row(&ev_flat);
                    let next_av = self.normalize_variant_row(&av_flat);
                    let changed = next_ev.tail != ev_flat.tail
                        || next_av.tail != av_flat.tail
                        || next_ev.cases.len() != ev_flat.cases.len()
                        || next_av.cases.len() != av_flat.cases.len();
                    ev_flat = next_ev;
                    av_flat = next_av;
                    if !changed {
                        break;
                    }
                }
                let mut missing_throw: FxIndexMap<Symbol, Option<TyId>> = fx_index_map();
                for (&tag, &act_p) in &av_flat.cases {
                    if ev_flat.cases.contains_key(&tag) {
                        continue;
                    }
                    if matches!(ev_flat.tail, RowTail::Infer(_)) {
                        missing_throw.insert(tag, act_p);
                    } else if exp_tail_allows_throw {
                        extra_throw_cases.insert(tag, act_p);
                    } else {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0402,
                                format!(
                                    "function throws undeclared variant `#{}`",
                                    interner.resolve(tag)
                                ),
                            )
                            .with_primary_label(span, "incompatible `Throw` effect"),
                        );
                    }
                }
                match ev_flat.tail {
                    RowTail::Infer(ev_rv) => {
                        let ok_lacks = self.check_lacks(
                            ev_rv,
                            missing_throw.keys().copied(),
                            interner,
                            "variant tag",
                            span,
                            diagnostics,
                        );
                        let occurs = missing_throw
                            .values()
                            .flatten()
                            .any(|&t| self.occurs_row(tys, ev_rv, t));
                        if occurs {
                            diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0302,
                                    "infinite `Throw` variant row detected (occurs check)",
                                )
                                .with_primary_label(span, "cyclic `Throw` row"),
                            );
                        } else if ok_lacks {
                            match av_flat.tail {
                                RowTail::Closed | RowTail::Error => {
                                    if !missing_throw.is_empty() {
                                        let mut next_lacks = self.row_lacks(ev_rv);
                                        next_lacks.extend(missing_throw.keys().copied());
                                        let next_rv =
                                            self.fresh_row_var(RowKind::Variant, next_lacks);
                                        self.row_vars[ev_rv.0 as usize] =
                                            RowVarState::LinkedVariant(VariantRow {
                                                cases: missing_throw,
                                                tail: RowTail::Infer(next_rv),
                                            });
                                    }
                                }
                                RowTail::Param(p) => {
                                    if self.check_param_lacks(
                                        ev_rv,
                                        p,
                                        ctx.param_lacks,
                                        interner,
                                        "variant tag",
                                        span,
                                        diagnostics,
                                    ) {
                                        self.row_vars[ev_rv.0 as usize] =
                                            RowVarState::LinkedVariant(VariantRow {
                                                cases: missing_throw,
                                                tail: RowTail::Param(p),
                                            });
                                    }
                                }
                                RowTail::Infer(av_rv) => {
                                    if av_rv == ev_rv {
                                        if !missing_throw.is_empty() {
                                            diagnostics.push(
                                                Diagnostic::error(
                                                    ErrorCode::E0302,
                                                    "infinite `Throw` variant row detected (occurs check)",
                                                )
                                                .with_primary_label(span, "cyclic `Throw` row"),
                                            );
                                        }
                                    } else {
                                        let mut merged_lacks = self.row_lacks(ev_rv);
                                        merged_lacks.extend(self.row_lacks(av_rv));
                                        merged_lacks.extend(missing_throw.keys().copied());
                                        let shared_rv =
                                            self.fresh_row_var(RowKind::Variant, merged_lacks);
                                        self.row_vars[ev_rv.0 as usize] =
                                            RowVarState::LinkedVariant(VariantRow {
                                                cases: missing_throw,
                                                tail: RowTail::Infer(shared_rv),
                                            });
                                        self.row_vars[av_rv.0 as usize] =
                                            RowVarState::LinkedVariant(VariantRow {
                                                cases: fx_index_map(),
                                                tail: RowTail::Infer(shared_rv),
                                            });
                                    }
                                }
                            }
                        }
                    }
                    _ => match av_flat.tail {
                        RowTail::Closed | RowTail::Error => {}
                        RowTail::Param(p) => {
                            if ev_flat.tail == RowTail::Param(p) {
                                // exact open row match
                            } else if exp_tail_allows_throw {
                                extra_throw_tail = RowTail::Param(p);
                            } else {
                                diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0402,
                                        "function throws open variant row not allowed by expected signature",
                                    )
                                    .with_primary_label(span, "incompatible open `Throw` row"),
                                );
                            }
                        }
                        RowTail::Infer(rv) => {
                            if exp_tail_allows_throw {
                                extra_throw_tail = RowTail::Infer(rv);
                            } else if let RowTail::Param(p) = ev_flat.tail {
                                if self.check_param_lacks(
                                    rv,
                                    p,
                                    ctx.param_lacks,
                                    interner,
                                    "variant tag",
                                    span,
                                    diagnostics,
                                ) {
                                    self.row_vars[rv.0 as usize] =
                                        RowVarState::LinkedVariant(VariantRow {
                                            cases: fx_index_map(),
                                            tail: RowTail::Param(p),
                                        });
                                }
                            } else if ev_flat.tail == RowTail::Closed {
                                self.close_variant_row_var(rv);
                            }
                        }
                    },
                }
            }
            (None, Some(av)) => {
                let av_flat = self.normalize_variant_row(av);
                if exp_tail_allows_throw {
                    for (&tag, &p) in &av_flat.cases {
                        extra_throw_cases.insert(tag, p);
                    }
                    extra_throw_tail = av_flat.tail;
                } else {
                    for &tag in av_flat.cases.keys() {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0402,
                                format!(
                                    "function throws `#{}` where no `Throw` effect is allowed",
                                    interner.resolve(tag)
                                ),
                            )
                            .with_primary_label(span, "unexpected `Throw` effect"),
                        );
                    }
                    match av_flat.tail {
                        RowTail::Param(_) => {
                            diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0402,
                                    "function throws polymorphic variant row where no `Throw` effect is allowed",
                                )
                                .with_primary_label(span, "unexpected open `Throw` effect"),
                            );
                        }
                        RowTail::Infer(rv) => {
                            self.close_variant_row_var(rv);
                        }
                        RowTail::Closed | RowTail::Error => {}
                    }
                }
            }
        }

        // Effect tail compatibility
        let extra_ask = (extra_ask_present
            || !extra_ask_fields.is_empty()
            || extra_ask_tail != RowTail::Closed)
            .then(|| RecordRow::open(extra_ask_fields, extra_ask_tail));
        let extra_throw = (!extra_throw_cases.is_empty() || extra_throw_tail != RowTail::Closed)
            .then(|| VariantRow::open(extra_throw_cases, extra_throw_tail));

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

    fn unify_generic_arg(
        &mut self,
        tys: &mut TyInterner,
        ctx: UnifyCtx<'_>,
        a1: GenericArg,
        a2: GenericArg,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        match (a1, a2) {
            (GenericArg::Type(t1), GenericArg::Type(t2)) => {
                self.unify(tys, ctx, t1, t2, span, diagnostics);
            }
            (GenericArg::RecordRow(r1), GenericArg::RecordRow(r2)) => {
                self.unify_record_rows(tys, ctx, &r1, &r2, span, diagnostics);
            }
            (GenericArg::VariantRow(v1), GenericArg::VariantRow(v2)) => {
                self.unify_variant_rows(tys, ctx, &v1, &v2, span, diagnostics);
            }
            (GenericArg::RowTail(t1), GenericArg::RowTail(t2)) => {
                let is_variant = match (t1, t2) {
                    (RowTail::Infer(rv), _) | (_, RowTail::Infer(rv)) => {
                        self.row_var_kind(rv) == RowKind::Variant
                    }
                    _ => false,
                };
                if is_variant {
                    self.unify_variant_rows(
                        tys,
                        ctx,
                        &VariantRow::open(fx_index_map(), t1),
                        &VariantRow::open(fx_index_map(), t2),
                        span,
                        diagnostics,
                    );
                } else {
                    self.unify_record_rows(
                        tys,
                        ctx,
                        &RecordRow::open(fx_index_map(), t1),
                        &RecordRow::open(fx_index_map(), t2),
                        span,
                        diagnostics,
                    );
                }
            }
            (GenericArg::RowTail(t1), GenericArg::RecordRow(r2)) => {
                self.unify_record_rows(
                    tys,
                    ctx,
                    &RecordRow::open(fx_index_map(), t1),
                    &r2,
                    span,
                    diagnostics,
                );
            }
            (GenericArg::RecordRow(r1), GenericArg::RowTail(t2)) => {
                self.unify_record_rows(
                    tys,
                    ctx,
                    &r1,
                    &RecordRow::open(fx_index_map(), t2),
                    span,
                    diagnostics,
                );
            }
            (GenericArg::RowTail(t1), GenericArg::VariantRow(v2)) => {
                self.unify_variant_rows(
                    tys,
                    ctx,
                    &VariantRow::open(fx_index_map(), t1),
                    &v2,
                    span,
                    diagnostics,
                );
            }
            (GenericArg::VariantRow(v1), GenericArg::RowTail(t2)) => {
                self.unify_variant_rows(
                    tys,
                    ctx,
                    &v1,
                    &VariantRow::open(fx_index_map(), t2),
                    span,
                    diagnostics,
                );
            }
            _ => {
                diagnostics.push(
                    Diagnostic::error(ErrorCode::E0300, "generic argument kind mismatch")
                        .with_primary_label(span, "incompatible generic arguments"),
                );
            }
        }
    }

    /// Rémy record row unification with Lacks constraints (ADR-0003).
    pub fn unify_record_rows(
        &mut self,
        tys: &mut TyInterner,
        ctx: UnifyCtx<'_>,
        raw_r1: &RecordRow,
        raw_r2: &RecordRow,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let interner = ctx.interner;
        let r1 = self.normalize_record_row(raw_r1);
        let r2 = self.normalize_record_row(raw_r2);

        let mut only1 = fx_index_map();
        let mut only2 = fx_index_map();
        let mut common = Vec::new();

        for (&k, &v1) in &r1.fields {
            if let Some(&v2) = r2.fields.get(&k) {
                common.push((v1, v2));
            } else {
                only1.insert(k, v1);
            }
        }
        for (&k, &v2) in &r2.fields {
            if !r1.fields.contains_key(&k) {
                only2.insert(k, v2);
            }
        }

        for (v1, v2) in common {
            self.unify(tys, ctx, v1, v2, span, diagnostics);
        }

        // Re-normalize remainder rows in case unifying common fields linked `r1.tail` or `r2.tail`!
        let rem1 = self.normalize_record_row(&RecordRow {
            fields: only1,
            tail: r1.tail,
        });
        let rem2 = self.normalize_record_row(&RecordRow {
            fields: only2,
            tail: r2.tail,
        });
        if rem1.tail != r1.tail || rem2.tail != r2.tail {
            self.unify_record_rows(tys, ctx, &rem1, &rem2, span, diagnostics);
            return;
        }
        let only1 = rem1.fields;
        let only2 = rem2.fields;

        match (rem1.tail, rem2.tail) {
            (RowTail::Error, _) | (_, RowTail::Error) => {}
            (RowTail::Closed, RowTail::Closed) => {
                if !only1.is_empty() || !only2.is_empty() {
                    self.emit_record_row_mismatch(interner, &only1, &only2, span, diagnostics);
                }
            }
            (RowTail::Param(p1), RowTail::Param(p2)) => {
                if p1 != p2 || !only1.is_empty() || !only2.is_empty() {
                    self.emit_record_row_mismatch(interner, &only1, &only2, span, diagnostics);
                }
            }
            (RowTail::Param(_), RowTail::Closed) | (RowTail::Closed, RowTail::Param(_)) => {
                self.emit_record_row_mismatch(interner, &only1, &only2, span, diagnostics);
            }
            (RowTail::Infer(v), other_tail @ (RowTail::Closed | RowTail::Param(_))) => {
                if !only1.is_empty() {
                    self.emit_record_row_mismatch(interner, &only1, &only2, span, diagnostics);
                    return;
                }
                if !self.check_lacks(
                    v,
                    only2.keys().copied(),
                    interner,
                    "field",
                    span,
                    diagnostics,
                ) {
                    return;
                }
                if let RowTail::Param(p) = other_tail
                    && !self.check_param_lacks(
                        v,
                        p,
                        ctx.param_lacks,
                        interner,
                        "field",
                        span,
                        diagnostics,
                    )
                {
                    return;
                }
                if only2.values().any(|&t| self.occurs_row(tys, v, t)) {
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0302,
                            "infinite record row detected (occurs check)",
                        )
                        .with_primary_label(span, "cyclic record row"),
                    );
                    return;
                }
                self.row_vars[v.0 as usize] = RowVarState::LinkedRecord(RecordRow {
                    fields: only2,
                    tail: other_tail,
                });
            }
            (other_tail @ (RowTail::Closed | RowTail::Param(_)), RowTail::Infer(v)) => {
                if !only2.is_empty() {
                    self.emit_record_row_mismatch(interner, &only1, &only2, span, diagnostics);
                    return;
                }
                if !self.check_lacks(
                    v,
                    only1.keys().copied(),
                    interner,
                    "field",
                    span,
                    diagnostics,
                ) {
                    return;
                }
                if let RowTail::Param(p) = other_tail
                    && !self.check_param_lacks(
                        v,
                        p,
                        ctx.param_lacks,
                        interner,
                        "field",
                        span,
                        diagnostics,
                    )
                {
                    return;
                }
                if only1.values().any(|&t| self.occurs_row(tys, v, t)) {
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0302,
                            "infinite record row detected (occurs check)",
                        )
                        .with_primary_label(span, "cyclic record row"),
                    );
                    return;
                }
                self.row_vars[v.0 as usize] = RowVarState::LinkedRecord(RecordRow {
                    fields: only1,
                    tail: other_tail,
                });
            }
            (RowTail::Infer(v1), RowTail::Infer(v2)) => {
                if v1 == v2 {
                    if !only1.is_empty() || !only2.is_empty() {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0302,
                                "infinite record row detected (self-referential row variable)",
                            )
                            .with_primary_label(span, "cyclic record row"),
                        );
                    }
                    return;
                }
                let ok1 = self.check_lacks(
                    v1,
                    only2.keys().copied(),
                    interner,
                    "field",
                    span,
                    diagnostics,
                );
                let ok2 = self.check_lacks(
                    v2,
                    only1.keys().copied(),
                    interner,
                    "field",
                    span,
                    diagnostics,
                );
                if !ok1 || !ok2 {
                    return;
                }
                let v1_in_only2 = only2.values().any(|&t| self.occurs_row(tys, v1, t));
                let v2_in_only1 = only1.values().any(|&t| self.occurs_row(tys, v2, t));
                let mutual_cycle = only1.values().any(|&t| self.occurs_row(tys, v1, t))
                    && only2.values().any(|&t| self.occurs_row(tys, v2, t));
                if v1_in_only2 || v2_in_only1 || mutual_cycle {
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0302,
                            "infinite record row detected (occurs check)",
                        )
                        .with_primary_label(span, "cyclic record row"),
                    );
                    return;
                }
                let mut merged_lacks = self.row_lacks(v1);
                merged_lacks.extend(self.row_lacks(v2));
                merged_lacks.extend(only1.keys().copied());
                merged_lacks.extend(only2.keys().copied());
                let v3 = self.fresh_row_var(RowKind::Record, merged_lacks);
                self.row_vars[v1.0 as usize] = RowVarState::LinkedRecord(RecordRow {
                    fields: only2,
                    tail: RowTail::Infer(v3),
                });
                self.row_vars[v2.0 as usize] = RowVarState::LinkedRecord(RecordRow {
                    fields: only1,
                    tail: RowTail::Infer(v3),
                });
            }
        }
    }

    /// Rémy variant row unification with Lacks constraints (ADR-0003).
    pub fn unify_variant_rows(
        &mut self,
        tys: &mut TyInterner,
        ctx: UnifyCtx<'_>,
        raw_v1: &VariantRow,
        raw_v2: &VariantRow,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let interner = ctx.interner;
        let v1 = self.normalize_variant_row(raw_v1);
        let v2 = self.normalize_variant_row(raw_v2);

        let mut only1 = fx_index_map();
        let mut only2 = fx_index_map();
        let mut common = Vec::new();

        for (&tag, &p1) in &v1.cases {
            if let Some(&p2) = v2.cases.get(&tag) {
                common.push((tag, p1, p2));
            } else {
                only1.insert(tag, p1);
            }
        }
        for (&tag, &p2) in &v2.cases {
            if !v1.cases.contains_key(&tag) {
                only2.insert(tag, p2);
            }
        }

        for (tag, p1, p2) in common {
            match (p1, p2) {
                (Some(t1), Some(t2)) => {
                    self.unify(tys, ctx, t1, t2, span, diagnostics);
                }
                (None, None) => {}
                _ => {
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0312,
                            format!(
                                "variant tag `#{}` payload mismatch (0-arg tag vs payload tag)",
                                interner.resolve(tag)
                            ),
                        )
                        .with_primary_label(span, "payload presence differs"),
                    );
                }
            }
        }

        // Re-normalize remainder rows in case unifying common payloads linked `v1.tail` or `v2.tail`!
        let rem1 = self.normalize_variant_row(&VariantRow {
            cases: only1,
            tail: v1.tail,
        });
        let rem2 = self.normalize_variant_row(&VariantRow {
            cases: only2,
            tail: v2.tail,
        });
        if rem1.tail != v1.tail || rem2.tail != v2.tail {
            self.unify_variant_rows(tys, ctx, &rem1, &rem2, span, diagnostics);
            return;
        }
        let only1 = rem1.cases;
        let only2 = rem2.cases;

        match (rem1.tail, rem2.tail) {
            (RowTail::Error, _) | (_, RowTail::Error) => {}
            (RowTail::Closed, RowTail::Closed) => {
                if !only1.is_empty() || !only2.is_empty() {
                    self.emit_variant_row_mismatch(interner, &only1, &only2, span, diagnostics);
                }
            }
            (RowTail::Param(p1), RowTail::Param(p2)) => {
                if p1 != p2 || !only1.is_empty() || !only2.is_empty() {
                    self.emit_variant_row_mismatch(interner, &only1, &only2, span, diagnostics);
                }
            }
            (RowTail::Param(_), RowTail::Closed) | (RowTail::Closed, RowTail::Param(_)) => {
                self.emit_variant_row_mismatch(interner, &only1, &only2, span, diagnostics);
            }
            (RowTail::Infer(rv), other_tail @ (RowTail::Closed | RowTail::Param(_))) => {
                if !only1.is_empty() {
                    self.emit_variant_row_mismatch(interner, &only1, &only2, span, diagnostics);
                    return;
                }
                if !self.check_lacks(
                    rv,
                    only2.keys().copied(),
                    interner,
                    "variant tag",
                    span,
                    diagnostics,
                ) {
                    return;
                }
                if let RowTail::Param(p) = other_tail
                    && !self.check_param_lacks(
                        rv,
                        p,
                        ctx.param_lacks,
                        interner,
                        "variant tag",
                        span,
                        diagnostics,
                    )
                {
                    return;
                }
                if only2
                    .values()
                    .flatten()
                    .any(|&t| self.occurs_row(tys, rv, t))
                {
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0302,
                            "infinite variant row detected (occurs check)",
                        )
                        .with_primary_label(span, "cyclic variant row"),
                    );
                    return;
                }
                self.row_vars[rv.0 as usize] = RowVarState::LinkedVariant(VariantRow {
                    cases: only2,
                    tail: other_tail,
                });
            }
            (other_tail @ (RowTail::Closed | RowTail::Param(_)), RowTail::Infer(rv)) => {
                if !only2.is_empty() {
                    self.emit_variant_row_mismatch(interner, &only1, &only2, span, diagnostics);
                    return;
                }
                if !self.check_lacks(
                    rv,
                    only1.keys().copied(),
                    interner,
                    "variant tag",
                    span,
                    diagnostics,
                ) {
                    return;
                }
                if let RowTail::Param(p) = other_tail
                    && !self.check_param_lacks(
                        rv,
                        p,
                        ctx.param_lacks,
                        interner,
                        "variant tag",
                        span,
                        diagnostics,
                    )
                {
                    return;
                }
                if only1
                    .values()
                    .flatten()
                    .any(|&t| self.occurs_row(tys, rv, t))
                {
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0302,
                            "infinite variant row detected (occurs check)",
                        )
                        .with_primary_label(span, "cyclic variant row"),
                    );
                    return;
                }
                self.row_vars[rv.0 as usize] = RowVarState::LinkedVariant(VariantRow {
                    cases: only1,
                    tail: other_tail,
                });
            }
            (RowTail::Infer(rv1), RowTail::Infer(rv2)) => {
                if rv1 == rv2 {
                    if !only1.is_empty() || !only2.is_empty() {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0302,
                                "infinite variant row detected (self-referential row variable)",
                            )
                            .with_primary_label(span, "cyclic variant row"),
                        );
                    }
                    return;
                }
                let ok1 = self.check_lacks(
                    rv1,
                    only2.keys().copied(),
                    interner,
                    "variant tag",
                    span,
                    diagnostics,
                );
                let ok2 = self.check_lacks(
                    rv2,
                    only1.keys().copied(),
                    interner,
                    "variant tag",
                    span,
                    diagnostics,
                );
                if !ok1 || !ok2 {
                    return;
                }
                let rv1_in_only2 = only2
                    .values()
                    .flatten()
                    .any(|&t| self.occurs_row(tys, rv1, t));
                let rv2_in_only1 = only1
                    .values()
                    .flatten()
                    .any(|&t| self.occurs_row(tys, rv2, t));
                let mutual_cycle = only1
                    .values()
                    .flatten()
                    .any(|&t| self.occurs_row(tys, rv1, t))
                    && only2
                        .values()
                        .flatten()
                        .any(|&t| self.occurs_row(tys, rv2, t));
                if rv1_in_only2 || rv2_in_only1 || mutual_cycle {
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0302,
                            "infinite variant row detected (occurs check)",
                        )
                        .with_primary_label(span, "cyclic variant row"),
                    );
                    return;
                }
                let mut merged_lacks = self.row_lacks(rv1);
                merged_lacks.extend(self.row_lacks(rv2));
                merged_lacks.extend(only1.keys().copied());
                merged_lacks.extend(only2.keys().copied());
                let rv3 = self.fresh_row_var(RowKind::Variant, merged_lacks);
                self.row_vars[rv1.0 as usize] = RowVarState::LinkedVariant(VariantRow {
                    cases: only2,
                    tail: RowTail::Infer(rv3),
                });
                self.row_vars[rv2.0 as usize] = RowVarState::LinkedVariant(VariantRow {
                    cases: only1,
                    tail: RowTail::Infer(rv3),
                });
            }
        }
    }

    fn check_lacks(
        &self,
        var: RowVarId,
        incoming: impl Iterator<Item = Symbol>,
        interner: &Interner,
        noun: &str,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> bool {
        let lacks = self.row_lacks(var);
        let mut ok = true;
        for sym in incoming {
            if lacks.contains(&sym) {
                diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0311,
                        format!(
                            "duplicate {noun} `{}` violates row lacks constraint",
                            interner.resolve(sym)
                        ),
                    )
                    .with_primary_label(
                        span,
                        format!("row already contains `{}`", interner.resolve(sym)),
                    ),
                );
                ok = false;
            }
        }
        ok
    }

    #[allow(clippy::too_many_arguments)]
    fn check_param_lacks(
        &self,
        var: RowVarId,
        param: TypeParamId,
        param_lacks: &FxIndexMap<TypeParamId, FxIndexSet<Symbol>>,
        interner: &Interner,
        noun: &str,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> bool {
        let required = self.row_lacks(var);
        let guaranteed = param_lacks.get(&param);
        let mut ok = true;
        for sym in required {
            if !guaranteed.is_some_and(|set| set.contains(&sym)) {
                diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0311,
                        format!(
                            "row parameter is not guaranteed to lack {noun} `{}`",
                            interner.resolve(sym)
                        ),
                    )
                    .with_primary_label(span, "missing lacks constraint on rigid row parameter"),
                );
                ok = false;
            }
        }
        ok
    }

    fn emit_record_row_mismatch(
        &self,
        interner: &Interner,
        only1: &FxIndexMap<Symbol, TyId>,
        only2: &FxIndexMap<Symbol, TyId>,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let mut parts = Vec::new();
        if !only1.is_empty() {
            let names: Vec<&str> = only1.keys().map(|&k| interner.resolve(k)).collect();
            parts.push(format!("missing field(s): {}", names.join(", ")));
        }
        if !only2.is_empty() {
            let names: Vec<&str> = only2.keys().map(|&k| interner.resolve(k)).collect();
            parts.push(format!("unexpected field(s): {}", names.join(", ")));
        }
        if parts.is_empty() {
            parts.push("row tails do not match".to_owned());
        }
        diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0310,
                format!("record row mismatch: {}", parts.join("; ")),
            )
            .with_primary_label(span, "record fields do not match"),
        );
    }

    fn emit_variant_row_mismatch(
        &self,
        interner: &Interner,
        only1: &FxIndexMap<Symbol, Option<TyId>>,
        only2: &FxIndexMap<Symbol, Option<TyId>>,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let mut parts = Vec::new();
        if !only1.is_empty() {
            let names: Vec<String> = only1
                .keys()
                .map(|&k| format!("#{}", interner.resolve(k)))
                .collect();
            parts.push(format!("missing tag(s): {}", names.join(", ")));
        }
        if !only2.is_empty() {
            let names: Vec<String> = only2
                .keys()
                .map(|&k| format!("#{}", interner.resolve(k)))
                .collect();
            parts.push(format!("unexpected tag(s): {}", names.join(", ")));
        }
        if parts.is_empty() {
            parts.push("variant row tails do not match".to_owned());
        }
        diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0300,
                format!("variant row mismatch: {}", parts.join("; ")),
            )
            .with_primary_label(span, "variant tags do not match"),
        );
    }

    fn emit_mismatch(
        &self,
        tys: &TyInterner,
        interner: &Interner,
        expected: TyId,
        actual: TyId,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let exp_str = tys.display(expected, interner);
        let act_str = tys.display(actual, interner);
        diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0300,
                format!("type mismatch: expected `{exp_str}`, found `{act_str}`"),
            )
            .with_primary_label(span, format!("expected `{exp_str}`, found `{act_str}`")),
        );
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use yuzu_base::{FileId, TextRange};

    use super::*;

    fn dummy_span() -> Span {
        Span::new(FileId::new(0), TextRange::new(0.into(), 0.into()))
    }

    proptest! {
        #[test]
        fn remy_record_unification_obeys_reflexivity_symmetry_and_order_independence(
            keys in prop::collection::btree_set("[a-z]{1,4}", 0..6)
        ) {
            let mut interner = Interner::new();
            let mut tys = TyInterner::new();
            let empty_scopes = fx_index_set();
            let empty_lacks = fx_index_map();

            let syms: Vec<Symbol> = keys.iter().map(|k| interner.intern(k)).collect();
            let ctx = UnifyCtx {
                interner: &interner,
                transparent_scopes: &empty_scopes,
                param_lacks: &empty_lacks,
            };
            let mut fwd = fx_index_map();
            for &s in &syms {
                fwd.insert(s, tys.int);
            }
            let mut rev = fx_index_map();
            for &s in syms.iter().rev() {
                rev.insert(s, tys.int);
            }

            let t_fwd = tys.alloc(TyKind::Record(RecordRow::closed(fwd)));
            let t_rev = tys.alloc(TyKind::Record(RecordRow::closed(rev)));

            // Reflexivity
            let mut u1 = UnifyTable::new();
            let mut d1 = Vec::new();
            u1.unify(&mut tys, ctx, t_fwd, t_fwd, dummy_span(), &mut d1);
            prop_assert!(d1.is_empty());

            // Field-order independence & symmetry
            let mut u2 = UnifyTable::new();
            let mut d2 = Vec::new();
            u2.unify(&mut tys, ctx, t_fwd, t_rev, dummy_span(), &mut d2);
            prop_assert!(d2.is_empty());

            let mut u3 = UnifyTable::new();
            let mut d3 = Vec::new();
            u3.unify(&mut tys, ctx, t_rev, t_fwd, dummy_span(), &mut d3);
            prop_assert!(d3.is_empty());
        }

        #[test]
        fn remy_lacks_constraint_rejects_duplicate_label(
            forbidden in "[a-z]{1,4}",
            extra in "[a-z]{1,4}"
        ) {
            let mut interner = Interner::new();
            let mut tys = TyInterner::new();
            let empty_scopes = fx_index_set();
            let empty_lacks = fx_index_map();

            let k_forbid = interner.intern(&forbidden);
            let k_extra = interner.intern(&extra);
            let ctx = UnifyCtx {
                interner: &interner,
                transparent_scopes: &empty_scopes,
                param_lacks: &empty_lacks,
            };

            let mut u = UnifyTable::new();
            let mut lacks = fx_index_set();
            lacks.insert(k_forbid);
            let rv = u.fresh_row_var(RowKind::Record, lacks);

            let open_ty = tys.alloc(TyKind::Record(RecordRow::open(fx_index_map(), RowTail::Infer(rv))));
            let mut concrete_fields = fx_index_map();
            concrete_fields.insert(k_forbid, tys.int);
            concrete_fields.insert(k_extra, tys.string);
            let concrete_ty = tys.alloc(TyKind::Record(RecordRow::closed(concrete_fields)));

            let mut diags = Vec::new();
            u.unify(&mut tys, ctx, open_ty, concrete_ty, dummy_span(), &mut diags);
            prop_assert!(diags.iter().any(|d| d.code == ErrorCode::E0311));
        }
    }

    #[test]
    fn normalize_and_validate_effect_row_enforces_lacks_on_open_cur_tail_and_canon_fn_distinguishes_pinned_abi()
     {
        let mut interner = Interner::new();
        let mut tys = TyInterner::new();
        let empty_scopes = fx_index_set();
        let empty_lacks = fx_index_map();
        let dup_sym = interner.intern("Dup");
        let ctx = UnifyCtx {
            interner: &interner,
            transparent_scopes: &empty_scopes,
            param_lacks: &empty_lacks,
        };

        // Finding #3: merging closed `Throw<[#Dup(Int)]>` into open `cur.tail = RowTail::Infer(rv)`
        // must add `#Dup` to `rv`'s lacks set so binding `rv` to `[#Dup(String)]` emits E0311.
        let mut u = UnifyTable::new();
        let rv = u.fresh_row_var(RowKind::Variant, fx_index_set());
        let ev = u.fresh_eff_var();
        let mut closed_cases = fx_index_map();
        closed_cases.insert(dup_sym, Some(tys.int));
        u.link_eff_var(
            ev,
            EffectRow::new(
                None,
                Some(VariantRow::closed(closed_cases)),
                EffectTail::Closed,
            ),
        );
        let combined = EffectRow::new(
            None,
            Some(VariantRow::open(fx_index_map(), RowTail::Infer(rv))),
            EffectTail::Infer(ev),
        );
        let mut diags = Vec::new();
        let _ =
            u.normalize_and_validate_effect_row(&mut tys, ctx, &combined, dummy_span(), &mut diags);
        assert!(diags.is_empty());

        let mut conflict_cases = fx_index_map();
        conflict_cases.insert(dup_sym, Some(tys.string));
        let open_v = tys.alloc(TyKind::Variant(VariantRow::open(
            fx_index_map(),
            RowTail::Infer(rv),
        )));
        let conflict_v = tys.alloc(TyKind::Variant(VariantRow::closed(conflict_cases)));
        u.unify(&mut tys, ctx, open_v, conflict_v, dummy_span(), &mut diags);
        assert!(
            diags.iter().any(|d| d.code == ErrorCode::E0311),
            "expected E0311 when binding rv to duplicate #Dup after merging closed Throw into open cur.tail, got: {diags:?}"
        );

        // Finding #4: CanonTy::Fn must distinguish Pure vs pinned WithCtx pure functions.
        let ev_pinned = u.fresh_eff_var_pinned_with_ctx();
        u.link_eff_var(ev_pinned, EffectRow::pure());
        let fn_pure = tys.alloc(TyKind::Fn {
            is_async: false,
            params: vec![],
            ret: tys.int,
            effects: EffectRow::pure(),
        });
        let fn_pinned = tys.alloc(TyKind::Fn {
            is_async: false,
            params: vec![],
            ret: tys.int,
            effects: EffectRow::new(None, None, EffectTail::Infer(ev_pinned)),
        });
        assert_ne!(
            u.canonical_ty(&tys, fn_pure, 32),
            u.canonical_ty(&tys, fn_pinned, 32),
            "CanonTy::Fn must distinguish Pure ABI from pinned WithCtx ABI"
        );

        // Round 2 Finding #3: fast-path must not drop act's effects when exp = ..?ev and act = { Throw<[#Dup]>, ..?ev }
        let ev_same = u.fresh_eff_var();
        let exp_same = EffectRow::new(None, None, EffectTail::Infer(ev_same));
        let mut boom_cases = fx_index_map();
        boom_cases.insert(dup_sym, None);
        let act_same = EffectRow::new(
            None,
            Some(VariantRow::closed(boom_cases)),
            EffectTail::Infer(ev_same),
        );
        let mut diags2 = Vec::new();
        u.unify_effect_rows(
            &mut tys,
            ctx,
            &exp_same,
            &act_same,
            dummy_span(),
            &mut diags2,
        );
        assert!(diags2.is_empty(), "unexpected diagnostics: {diags2:?}");
        let norm_same = u.normalize_effect_row(&exp_same);
        assert!(
            norm_same
                .throw
                .as_ref()
                .is_some_and(|v| v.cases.contains_key(&dup_sym)),
            "expected #Dup to be preserved when unifying `..?ev` with `Throw<[#Dup]>, ..?ev`"
        );
    }
}
