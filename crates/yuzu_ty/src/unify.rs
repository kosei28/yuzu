//! Rémy Row Unification with Lacks constraints, opaque type transparency, and coinductive
//! equi-recursive alias unification.

use yuzu_base::{FxIndexSet, Interner, Span, Symbol, fx_index_map, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_resolve::ScopeOwner;

use crate::ty::{
    GenericArg, RecordRow, RowKind, RowTail, RowVarId, TyId, TyInterner, TyKind, TyVarId,
    VariantRow,
};

#[derive(Copy, Clone, Debug)]
enum TyVarState {
    Unbound,
    Linked(TyId),
}

#[derive(Clone, Debug)]
enum RowVarState {
    Unbound {
        #[allow(dead_code)]
        kind: RowKind,
        lacks: FxIndexSet<Symbol>,
    },
    LinkedRecord(RecordRow),
    LinkedVariant(VariantRow),
}

/// Union-Find unification engine for types (`?T`) and Rémy rows (`..?r` / `..?v`) with Lacks.
#[derive(Clone, Debug, Default)]
pub struct UnifyTable {
    ty_vars: Vec<TyVarState>,
    row_vars: Vec<RowVarState>,
    /// Coinductive assumption set preventing infinite recursion when unifying recursive `TyKind::Alias`.
    active_pairs: FxIndexSet<(TyId, TyId)>,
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

    /// Add a lacks label to an unbound row variable.
    pub fn add_row_lacks(&mut self, var: RowVarId, label: Symbol) {
        if let Some(RowVarState::Unbound { lacks, .. }) = self.row_vars.get_mut(var.0 as usize) {
            lacks.insert(label);
        }
    }

    /// Inspect lacks labels on an unbound row variable.
    #[must_use]
    pub fn row_lacks(&self, var: RowVarId) -> FxIndexSet<Symbol> {
        match self.row_vars.get(var.0 as usize) {
            Some(RowVarState::Unbound { lacks, .. }) => lacks.clone(),
            _ => fx_index_set(),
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
                tys.alloc(TyKind::Fn {
                    is_async,
                    params: np,
                    ret: nr,
                    effects,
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
            TyKind::Fn { params, ret, .. } => {
                params
                    .iter()
                    .any(|&p| self.occurs_ty_inner(tys, needle, p, seen))
                    || self.occurs_ty_inner(tys, needle, *ret, seen)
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
            }),
            _ => false,
        }
    }

    fn occurs_row(&self, tys: &TyInterner, needle: RowVarId, ty: TyId) -> bool {
        let mut seen = fx_index_set();
        self.occurs_row_inner(tys, needle, ty, &mut seen)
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
            TyKind::Fn { params, ret, .. } => {
                params
                    .iter()
                    .any(|&p| self.occurs_row_inner(tys, needle, p, seen))
                    || self.occurs_row_inner(tys, needle, *ret, seen)
            }
            _ => false,
        }
    }

    /// Unify `expected` and `actual`, emitting structured diagnostics on mismatch.
    #[allow(clippy::too_many_arguments)]
    pub fn unify(
        &mut self,
        tys: &mut TyInterner,
        interner: &Interner,
        transparent_scopes: &FxIndexSet<ScopeOwner>,
        expected: TyId,
        actual: TyId,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let a = self.resolve(tys, expected);
        let b = self.resolve(tys, actual);
        if a == b {
            return;
        }

        // Error poisoning
        if matches!(tys.get(a), TyKind::Error) || matches!(tys.get(b), TyKind::Error) {
            return;
        }

        // `Never` (diverging expressions) unifies with any expected type
        if matches!(tys.get(a), TyKind::Never) || matches!(tys.get(b), TyKind::Never) {
            return;
        }

        // Coinductive assumption for equi-recursive `TyKind::Alias`
        if self.active_pairs.contains(&(a, b)) || self.active_pairs.contains(&(b, a)) {
            return;
        }

        // Unfold `TyKind::Alias` lazily (1 step) with coinductive cycle guard
        if let TyKind::Alias { def_id, args } = tys.get(a).clone() {
            if let Some(info) = tys.alias_defs.get(&def_id).cloned() {
                self.active_pairs.insert((a, b));
                let expanded = tys.substitute(info.target, &info.type_params, &args);
                self.unify(
                    tys,
                    interner,
                    transparent_scopes,
                    expanded,
                    b,
                    span,
                    diagnostics,
                );
                self.active_pairs.shift_remove(&(a, b));
                return;
            }
        }
        if let TyKind::Alias { def_id, args } = tys.get(b).clone() {
            if let Some(info) = tys.alias_defs.get(&def_id).cloned() {
                self.active_pairs.insert((a, b));
                let expanded = tys.substitute(info.target, &info.type_params, &args);
                self.unify(
                    tys,
                    interner,
                    transparent_scopes,
                    a,
                    expanded,
                    span,
                    diagnostics,
                );
                self.active_pairs.shift_remove(&(a, b));
                return;
            }
        }

        // Transparent opaque expansion inside defining module or descendant inline `mod`
        if let TyKind::Opaque { def_id, args } = tys.get(a).clone()
            && let Some(info) = tys.opaque_defs.get(&def_id).cloned()
            && transparent_scopes.contains(&info.owner)
        {
            let expanded = tys.substitute(info.underlying, &info.type_params, &args);
            self.unify(
                tys,
                interner,
                transparent_scopes,
                expanded,
                b,
                span,
                diagnostics,
            );
            return;
        }
        if let TyKind::Opaque { def_id, args } = tys.get(b).clone()
            && let Some(info) = tys.opaque_defs.get(&def_id).cloned()
            && transparent_scopes.contains(&info.owner)
        {
            let expanded = tys.substitute(info.underlying, &info.type_params, &args);
            self.unify(
                tys,
                interner,
                transparent_scopes,
                a,
                expanded,
                span,
                diagnostics,
            );
            return;
        }

        match (tys.get(a).clone(), tys.get(b).clone()) {
            (TyKind::Infer(v), _) => {
                if self.occurs_ty(tys, v, b) {
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0302,
                            "infinite type detected (occurs check)",
                        )
                        .with_primary_label(span, "cyclic type inference"),
                    );
                } else {
                    self.ty_vars[v.0 as usize] = TyVarState::Linked(b);
                }
            }
            (_, TyKind::Infer(v)) => {
                if self.occurs_ty(tys, v, a) {
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0302,
                            "infinite type detected (occurs check)",
                        )
                        .with_primary_label(span, "cyclic type inference"),
                    );
                } else {
                    self.ty_vars[v.0 as usize] = TyVarState::Linked(a);
                }
            }
            (TyKind::Unit, TyKind::Unit)
            | (TyKind::Bool, TyKind::Bool)
            | (TyKind::Int, TyKind::Int)
            | (TyKind::Float, TyKind::Float)
            | (TyKind::BigInt, TyKind::BigInt)
            | (TyKind::String, TyKind::String) => {}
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
                for (x1, x2) in a1.into_iter().zip(a2) {
                    self.unify_generic_arg(
                        tys,
                        interner,
                        transparent_scopes,
                        x1,
                        x2,
                        span,
                        diagnostics,
                    );
                }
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
                for (x1, x2) in a1.into_iter().zip(a2) {
                    self.unify_generic_arg(
                        tys,
                        interner,
                        transparent_scopes,
                        x1,
                        x2,
                        span,
                        diagnostics,
                    );
                }
            }
            (TyKind::Array(e1), TyKind::Array(e2)) => {
                self.unify(tys, interner, transparent_scopes, e1, e2, span, diagnostics);
            }
            (TyKind::Dict(k1, v1), TyKind::Dict(k2, v2)) => {
                self.unify(tys, interner, transparent_scopes, k1, k2, span, diagnostics);
                self.unify(tys, interner, transparent_scopes, v1, v2, span, diagnostics);
            }
            (TyKind::Task { ok: o1, err: e1 }, TyKind::Task { ok: o2, err: e2 }) => {
                self.unify(tys, interner, transparent_scopes, o1, o2, span, diagnostics);
                self.unify(tys, interner, transparent_scopes, e1, e2, span, diagnostics);
            }
            (TyKind::Tuple(t1), TyKind::Tuple(t2)) if t1.len() == t2.len() => {
                for (e1, e2) in t1.into_iter().zip(t2) {
                    self.unify(tys, interner, transparent_scopes, e1, e2, span, diagnostics);
                }
            }
            (TyKind::Record(r1), TyKind::Record(r2)) => {
                self.unify_record_rows(
                    tys,
                    interner,
                    transparent_scopes,
                    &r1,
                    &r2,
                    span,
                    diagnostics,
                );
            }
            (TyKind::Variant(v1), TyKind::Variant(v2)) => {
                self.unify_variant_rows(
                    tys,
                    interner,
                    transparent_scopes,
                    &v1,
                    &v2,
                    span,
                    diagnostics,
                );
            }
            (
                TyKind::Fn {
                    is_async: a1,
                    params: p1,
                    ret: r1,
                    ..
                },
                TyKind::Fn {
                    is_async: a2,
                    params: p2,
                    ret: r2,
                    ..
                },
            ) if a1 == a2 && p1.len() == p2.len() => {
                for (x1, x2) in p1.into_iter().zip(p2) {
                    self.unify(tys, interner, transparent_scopes, x1, x2, span, diagnostics);
                }
                self.unify(tys, interner, transparent_scopes, r1, r2, span, diagnostics);
            }
            _ => {
                self.emit_mismatch(tys, interner, a, b, span, diagnostics);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn unify_generic_arg(
        &mut self,
        tys: &mut TyInterner,
        interner: &Interner,
        transparent_scopes: &FxIndexSet<ScopeOwner>,
        a1: GenericArg,
        a2: GenericArg,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        match (a1, a2) {
            (GenericArg::Type(t1), GenericArg::Type(t2)) => {
                self.unify(tys, interner, transparent_scopes, t1, t2, span, diagnostics);
            }
            (GenericArg::RecordRow(r1), GenericArg::RecordRow(r2)) => {
                self.unify_record_rows(
                    tys,
                    interner,
                    transparent_scopes,
                    &r1,
                    &r2,
                    span,
                    diagnostics,
                );
            }
            (GenericArg::VariantRow(v1), GenericArg::VariantRow(v2)) => {
                self.unify_variant_rows(
                    tys,
                    interner,
                    transparent_scopes,
                    &v1,
                    &v2,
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
    #[allow(clippy::too_many_arguments)]
    pub fn unify_record_rows(
        &mut self,
        tys: &mut TyInterner,
        interner: &Interner,
        transparent_scopes: &FxIndexSet<ScopeOwner>,
        raw_r1: &RecordRow,
        raw_r2: &RecordRow,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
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
            self.unify(tys, interner, transparent_scopes, v1, v2, span, diagnostics);
        }

        match (r1.tail, r2.tail) {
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
                if only2.values().any(|&t| self.occurs_row(tys, v1, t))
                    || only1.values().any(|&t| self.occurs_row(tys, v2, t))
                {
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
    #[allow(clippy::too_many_arguments)]
    pub fn unify_variant_rows(
        &mut self,
        tys: &mut TyInterner,
        interner: &Interner,
        transparent_scopes: &FxIndexSet<ScopeOwner>,
        raw_v1: &VariantRow,
        raw_v2: &VariantRow,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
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
                    self.unify(tys, interner, transparent_scopes, t1, t2, span, diagnostics);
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

        match (v1.tail, v2.tail) {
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
                if only2
                    .values()
                    .flatten()
                    .any(|&t| self.occurs_row(tys, rv1, t))
                    || only1
                        .values()
                        .flatten()
                        .any(|&t| self.occurs_row(tys, rv2, t))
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

    fn emit_record_row_mismatch(
        &self,
        interner: &Interner,
        only1: &yuzu_base::FxIndexMap<Symbol, TyId>,
        only2: &yuzu_base::FxIndexMap<Symbol, TyId>,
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
        only1: &yuzu_base::FxIndexMap<Symbol, Option<TyId>>,
        only2: &yuzu_base::FxIndexMap<Symbol, Option<TyId>>,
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

            let syms: Vec<Symbol> = keys.iter().map(|k| interner.intern(k)).collect();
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
            u1.unify(&mut tys, &interner, &empty_scopes, t_fwd, t_fwd, dummy_span(), &mut d1);
            prop_assert!(d1.is_empty());

            // Field-order independence & symmetry
            let mut u2 = UnifyTable::new();
            let mut d2 = Vec::new();
            u2.unify(&mut tys, &interner, &empty_scopes, t_fwd, t_rev, dummy_span(), &mut d2);
            prop_assert!(d2.is_empty());

            let mut u3 = UnifyTable::new();
            let mut d3 = Vec::new();
            u3.unify(&mut tys, &interner, &empty_scopes, t_rev, t_fwd, dummy_span(), &mut d3);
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

            let k_forbid = interner.intern(&forbidden);
            let k_extra = interner.intern(&extra);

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
            u.unify(&mut tys, &interner, &empty_scopes, open_ty, concrete_ty, dummy_span(), &mut diags);
            prop_assert!(diags.iter().any(|d| d.code == ErrorCode::E0311));
        }
    }
}
