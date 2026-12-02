//! Encapsulated union-find variable store for type, Rémy row, and effect row inference variables.

use yuzu_base::{FxIndexSet, Span, Symbol, fx_index_map, fx_index_set, ice};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_resolve::TypeParamId;

use crate::ty::{
    EffVarId, EffectRow, EffectTail, GenericArg, RecordRow, RowKind, RowTail, RowVarId, TyId,
    TyInterner, TyKind, TyVarId, VariantRow,
};

/// Conflict discovered when enforcing a `Lacks` label constraint on an already-linked row var.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum RowLacksConflict {
    /// The row variable was already linked to a concrete row containing the forbidden label.
    AlreadyPresent,
    /// The row variable was linked to a rigid polymorphic row parameter tail (`..R`/`..V`).
    ParamTail(TypeParamId),
}

#[derive(Copy, Clone, Debug)]
pub(super) enum TyVarState {
    Unbound,
    Linked(TyId),
}

#[derive(Clone, Debug)]
pub(super) enum RowVarState {
    Unbound {
        kind: RowKind,
        lacks: FxIndexSet<Symbol>,
    },
    LinkedRecord(RecordRow),
    LinkedVariant(VariantRow),
}

#[derive(Clone, Debug)]
pub(super) enum EffVarState {
    Unbound {
        pinned_with_ctx: bool,
        /// `true` when this effect var was split off after its `Throw` portion was bound to a
        /// separate `Task` error row variable; prevents smuggling additional `Throw` effects.
        no_throw: bool,
    },
    Linked {
        row: EffectRow,
        /// Preserves `WithCtx` runtime ABI pinning without injecting a synthetic `Ask<{}>` effect.
        pinned_with_ctx: bool,
        no_throw: bool,
    },
}

/// Captured state of all inference variables for speculative unification rollback.
#[derive(Clone, Debug)]
pub struct VarSnapshot {
    ty_vars: Vec<TyVarState>,
    row_vars: Vec<RowVarState>,
    eff_vars: Vec<EffVarState>,
}

/// Encapsulated store for `?T`, `..?r`/`..?v`, and `..?e` inference variables.
#[derive(Clone, Debug, Default)]
pub(super) struct VarStore {
    ty_vars: Vec<TyVarState>,
    row_vars: Vec<RowVarState>,
    eff_vars: Vec<EffVarState>,
}

impl VarStore {
    #[must_use]
    pub(super) fn snapshot(&self) -> VarSnapshot {
        VarSnapshot {
            ty_vars: self.ty_vars.clone(),
            row_vars: self.row_vars.clone(),
            eff_vars: self.eff_vars.clone(),
        }
    }

    pub(super) fn rollback(&mut self, snap: VarSnapshot) {
        self.ty_vars = snap.ty_vars;
        self.row_vars = snap.row_vars;
        self.eff_vars = snap.eff_vars;
    }

    #[must_use]
    pub(super) fn ty_var_count(&self) -> u32 {
        u32::try_from(self.ty_vars.len()).unwrap_or(u32::MAX)
    }

    #[must_use]
    pub(super) fn eff_var_count(&self) -> u32 {
        u32::try_from(self.eff_vars.len()).unwrap_or(u32::MAX)
    }

    // ---- Type variables ----

    pub(super) fn fresh_ty_var(&mut self, tys: &mut TyInterner) -> TyId {
        let raw = u32::try_from(self.ty_vars.len()).unwrap_or_else(|_| {
            ice!("type inference variable table overflow");
        });
        let id = TyVarId(raw);
        self.ty_vars.push(TyVarState::Unbound);
        tys.alloc(TyKind::Infer(id))
    }

    pub(super) fn link_ty_var(&mut self, var: TyVarId, target: TyId) {
        if let Some(slot) = self.ty_vars.get_mut(var.0 as usize) {
            *slot = TyVarState::Linked(target);
        }
    }

    #[must_use]
    pub(super) fn resolve_ty(&self, tys: &TyInterner, mut id: TyId) -> TyId {
        while let TyKind::Infer(v) = tys.get(id) {
            match self.ty_vars.get(v.0 as usize) {
                Some(TyVarState::Linked(next)) => id = *next,
                _ => break,
            }
        }
        id
    }

    // ---- Row variables ----

    pub(super) fn fresh_row_var(&mut self, kind: RowKind, lacks: FxIndexSet<Symbol>) -> RowVarId {
        let raw = u32::try_from(self.row_vars.len()).unwrap_or_else(|_| {
            ice!("row inference variable table overflow");
        });
        let id = RowVarId(raw);
        self.row_vars.push(RowVarState::Unbound { kind, lacks });
        id
    }

    pub(super) fn link_record_row_var(&mut self, var: RowVarId, row: RecordRow) {
        let Some(slot) = self.row_vars.get_mut(var.0 as usize) else {
            ice!("record row variable out of bounds");
        };
        if !matches!(
            slot,
            RowVarState::Unbound {
                kind: RowKind::Record,
                ..
            }
        ) {
            ice!("attempted to link non-Record or already-linked row var as Record");
        }
        *slot = RowVarState::LinkedRecord(row);
    }

    pub(super) fn link_variant_row_var(&mut self, var: RowVarId, row: VariantRow) {
        let Some(slot) = self.row_vars.get_mut(var.0 as usize) else {
            ice!("variant row variable out of bounds");
        };
        if !matches!(
            slot,
            RowVarState::Unbound {
                kind: RowKind::Variant,
                ..
            }
        ) {
            ice!("attempted to link non-Variant or already-linked row var as Variant");
        }
        *slot = RowVarState::LinkedVariant(row);
    }

    #[must_use]
    pub(super) fn row_lacks(&self, var: RowVarId) -> FxIndexSet<Symbol> {
        match self.row_vars.get(var.0 as usize) {
            Some(RowVarState::Unbound { lacks, .. }) => lacks.clone(),
            _ => fx_index_set(),
        }
    }

    #[must_use]
    pub(super) fn row_var_kind(&self, var: RowVarId) -> RowKind {
        match self.row_vars.get(var.0 as usize) {
            Some(RowVarState::Unbound { kind, .. }) => *kind,
            Some(RowVarState::LinkedVariant(_)) => RowKind::Variant,
            _ => RowKind::Record,
        }
    }

    pub(super) fn add_row_lacks(
        &mut self,
        var: RowVarId,
        label: Symbol,
    ) -> Result<(), RowLacksConflict> {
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

    pub(super) fn close_record_row_var(&mut self, rv: RowVarId) {
        let flat = self.normalize_record_row(&RecordRow::open(fx_index_map(), RowTail::Infer(rv)));
        if let RowTail::Infer(tail_rv) = flat.tail {
            self.link_record_row_var(tail_rv, RecordRow::closed(fx_index_map()));
        }
    }

    pub(super) fn close_variant_row_var(&mut self, rv: RowVarId) {
        let flat =
            self.normalize_variant_row(&VariantRow::open(fx_index_map(), RowTail::Infer(rv)));
        if let RowTail::Infer(tail_rv) = flat.tail {
            self.link_variant_row_var(tail_rv, VariantRow::closed(fx_index_map()));
        }
    }

    #[must_use]
    pub(super) fn normalize_record_row(&self, row: &RecordRow) -> RecordRow {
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

    #[must_use]
    pub(super) fn normalize_variant_row(&self, row: &VariantRow) -> VariantRow {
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

    #[must_use]
    pub(super) fn resolve_row_tail_arg(&self, tail: RowTail) -> GenericArg {
        let RowTail::Infer(rv) = tail else {
            return GenericArg::RowTail(tail);
        };
        match self.row_vars.get(rv.0 as usize) {
            Some(RowVarState::LinkedRecord(_)) => {
                let flat = self.normalize_record_row(&RecordRow::open(fx_index_map(), tail));
                if flat.fields.is_empty() {
                    GenericArg::RowTail(flat.tail)
                } else {
                    GenericArg::RecordRow(flat)
                }
            }
            Some(RowVarState::LinkedVariant(_)) => {
                let flat = self.normalize_variant_row(&VariantRow::open(fx_index_map(), tail));
                if flat.cases.is_empty() {
                    GenericArg::RowTail(flat.tail)
                } else {
                    GenericArg::VariantRow(flat)
                }
            }
            _ => GenericArg::RowTail(tail),
        }
    }

    // ---- Effect variables ----

    pub(super) fn fresh_eff_var(&mut self, pinned_with_ctx: bool, no_throw: bool) -> EffVarId {
        let raw = u32::try_from(self.eff_vars.len()).unwrap_or_else(|_| {
            ice!("effect inference variable table overflow");
        });
        let id = EffVarId(raw);
        self.eff_vars.push(EffVarState::Unbound {
            pinned_with_ctx,
            no_throw,
        });
        id
    }

    #[must_use]
    pub(super) fn eff_var_state(&self, ev: EffVarId) -> Option<&EffVarState> {
        self.eff_vars.get(ev.0 as usize)
    }

    /// Returns `true` if `ev` or any node along its link chain is pinned to `WithCtx`.
    #[must_use]
    pub(super) fn is_eff_var_pinned_with_ctx(&self, ev: EffVarId) -> bool {
        let mut cur = ev;
        let mut visited = fx_index_set();
        while visited.insert(cur) {
            match self.eff_vars.get(cur.0 as usize) {
                Some(EffVarState::Unbound {
                    pinned_with_ctx, ..
                }) => return *pinned_with_ctx,
                Some(EffVarState::Linked {
                    row,
                    pinned_with_ctx,
                    ..
                }) => {
                    if *pinned_with_ctx || row.pinned_with_ctx {
                        return true;
                    }
                    match row.tail {
                        EffectTail::Infer(next) => cur = next,
                        _ => return false,
                    }
                }
                None => return false,
            }
        }
        false
    }

    /// Returns `true` if `ev` or any node along its link chain forbids `Throw`.
    #[must_use]
    pub(super) fn is_eff_var_no_throw(&self, ev: EffVarId) -> bool {
        let mut cur = ev;
        let mut visited = fx_index_set();
        while visited.insert(cur) {
            match self.eff_vars.get(cur.0 as usize) {
                Some(EffVarState::Unbound { no_throw, .. }) => return *no_throw,
                Some(EffVarState::Linked { row, no_throw, .. }) => {
                    if *no_throw {
                        return true;
                    }
                    match row.tail {
                        EffectTail::Infer(next) => cur = next,
                        _ => return false,
                    }
                }
                None => return false,
            }
        }
        false
    }

    pub(super) fn pin_eff_var_with_ctx(&mut self, ev: EffVarId) {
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
                    row,
                    pinned_with_ctx,
                    ..
                }) => {
                    *pinned_with_ctx = true;
                    match row.tail {
                        EffectTail::Infer(next_ev) => cur = next_ev,
                        _ => return,
                    }
                }
                None => return,
            }
        }
    }

    fn propagate_no_throw_chain(&mut self, ev: EffVarId) {
        let mut cur = ev;
        let mut visited = fx_index_set();
        while visited.insert(cur) {
            match self.eff_vars.get_mut(cur.0 as usize) {
                Some(EffVarState::Unbound { no_throw, .. }) => {
                    *no_throw = true;
                    return;
                }
                Some(EffVarState::Linked { row, no_throw, .. }) => {
                    *no_throw = true;
                    match row.tail {
                        EffectTail::Infer(next_ev) => cur = next_ev,
                        _ => return,
                    }
                }
                None => return,
            }
        }
    }

    pub(super) fn enforce_eff_var_no_throw(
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
                Some(EffVarState::Linked {
                    row: next,
                    no_throw,
                    ..
                }) => {
                    *no_throw = true;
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

    pub(super) fn link_eff_var(&mut self, ev: EffVarId, row: EffectRow) {
        let linked = self.normalize_effect_row(&row);
        let pinned = self.is_eff_var_pinned_with_ctx(ev) || linked.pinned_with_ctx;
        let forbid_throw = self.is_eff_var_no_throw(ev);
        if let EffectTail::Infer(other_ev) = linked.tail
            && other_ev != ev
        {
            if pinned {
                self.pin_eff_var_with_ctx(other_ev);
            }
            if forbid_throw {
                self.propagate_no_throw_chain(other_ev);
            }
        }
        if let Some(slot) = self.eff_vars.get_mut(ev.0 as usize) {
            *slot = EffVarState::Linked {
                row: linked,
                pinned_with_ctx: pinned,
                no_throw: forbid_throw,
            };
        }
    }

    #[must_use]
    pub(super) fn normalize_effect_row(&self, row: &EffectRow) -> EffectRow {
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
                    ..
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
                None => break,
            }
        }
        EffectRow {
            ask,
            throw,
            tail,
            pinned_with_ctx,
        }
    }
}
