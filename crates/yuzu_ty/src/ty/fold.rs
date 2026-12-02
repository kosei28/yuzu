//! Generic type traversal (`TyVisitor`), transformation (`TyFolder`), inference resolver
//! abstraction (`TyResolver`), and generic parameter substitution (`TypeSubstituter`).

use std::ops::ControlFlow;

use yuzu_base::{FxIndexMap, FxIndexSet, fx_index_map, fx_index_set};
use yuzu_resolve::TypeParamId;

use crate::ty::{
    EffectRow, EffectTail, GenericArg, RecordRow, RowTail, TyId, TyInterner, TyKind, VariantRow,
};

/// Resolves inference links on types, rows, and effect rows during read-only traversals
/// (canonicalization, occurs checks, head expansion, and normalization).
pub trait TyResolver {
    fn resolve_ty(&self, tys: &TyInterner, id: TyId) -> TyId;
    fn normalize_record_row(&self, row: &RecordRow) -> RecordRow;
    fn normalize_variant_row(&self, row: &VariantRow) -> VariantRow;
    fn normalize_effect_row(&self, row: &EffectRow) -> EffectRow;

    /// Resolve a `GenericArg::RowTail` if it is a linked row inference variable.
    fn resolve_row_tail_arg(&self, tail: RowTail) -> GenericArg {
        GenericArg::RowTail(tail)
    }
}

/// Identity [`TyResolver`] for contexts without an active [`crate::UnifyTable`].
#[derive(Copy, Clone, Debug, Default)]
pub struct NoopResolver;

impl TyResolver for NoopResolver {
    fn resolve_ty(&self, _tys: &TyInterner, id: TyId) -> TyId {
        id
    }

    fn normalize_record_row(&self, row: &RecordRow) -> RecordRow {
        row.clone()
    }

    fn normalize_variant_row(&self, row: &VariantRow) -> VariantRow {
        row.clone()
    }

    fn normalize_effect_row(&self, row: &EffectRow) -> EffectRow {
        row.clone()
    }
}

/// Short-circuiting read-only visitor over [`TyKind`] graphs.
pub trait TyVisitor: Sized {
    type Break;

    fn visit_ty(&mut self, tys: &TyInterner, id: TyId) -> ControlFlow<Self::Break> {
        walk_ty(self, tys, &NoopResolver, id)
    }

    fn visit_record_row(&mut self, tys: &TyInterner, row: &RecordRow) -> ControlFlow<Self::Break> {
        walk_record_row(self, tys, &NoopResolver, row)
    }

    fn visit_variant_row(
        &mut self,
        tys: &TyInterner,
        row: &VariantRow,
    ) -> ControlFlow<Self::Break> {
        walk_variant_row(self, tys, &NoopResolver, row)
    }

    fn visit_effect_row(&mut self, tys: &TyInterner, row: &EffectRow) -> ControlFlow<Self::Break> {
        walk_effect_row(self, tys, &NoopResolver, row)
    }

    fn visit_generic_arg(
        &mut self,
        tys: &TyInterner,
        arg: &GenericArg,
    ) -> ControlFlow<Self::Break> {
        walk_generic_arg(self, tys, &NoopResolver, arg)
    }

    fn visit_row_tail(&mut self, _tail: RowTail) -> ControlFlow<Self::Break> {
        ControlFlow::Continue(())
    }

    fn visit_effect_tail(&mut self, _tail: EffectTail) -> ControlFlow<Self::Break> {
        ControlFlow::Continue(())
    }
}

pub fn walk_ty<V: TyVisitor, R: TyResolver>(
    visitor: &mut V,
    tys: &TyInterner,
    resolver: &R,
    id: TyId,
) -> ControlFlow<V::Break> {
    let id = resolver.resolve_ty(tys, id);
    match tys.get(id) {
        TyKind::Unit
        | TyKind::Never
        | TyKind::Bool
        | TyKind::Int
        | TyKind::Float
        | TyKind::BigInt
        | TyKind::String
        | TyKind::Unknown
        | TyKind::Param(_)
        | TyKind::Infer(_)
        | TyKind::Error => ControlFlow::Continue(()),
        TyKind::Tuple(elems) => {
            for &e in elems {
                visitor.visit_ty(tys, e)?;
            }
            ControlFlow::Continue(())
        }
        TyKind::Array(elem) => visitor.visit_ty(tys, *elem),
        TyKind::Dict(k, v) => {
            visitor.visit_ty(tys, *k)?;
            visitor.visit_ty(tys, *v)
        }
        TyKind::Task { ok, err } => {
            visitor.visit_ty(tys, *ok)?;
            visitor.visit_ty(tys, *err)
        }
        TyKind::Record(row) => visitor.visit_record_row(tys, row),
        TyKind::Variant(row) => visitor.visit_variant_row(tys, row),
        TyKind::Fn {
            params,
            ret,
            effects,
            ..
        } => {
            for &p in params {
                visitor.visit_ty(tys, p)?;
            }
            visitor.visit_ty(tys, *ret)?;
            visitor.visit_effect_row(tys, effects)
        }
        TyKind::Opaque { args, .. } | TyKind::Extern { args, .. } | TyKind::Alias { args, .. } => {
            for arg in args {
                visitor.visit_generic_arg(tys, arg)?;
            }
            ControlFlow::Continue(())
        }
    }
}

pub fn walk_record_row<V: TyVisitor, R: TyResolver>(
    visitor: &mut V,
    tys: &TyInterner,
    resolver: &R,
    row: &RecordRow,
) -> ControlFlow<V::Break> {
    let flat = resolver.normalize_record_row(row);
    visitor.visit_row_tail(flat.tail)?;
    for &v in flat.fields.values() {
        visitor.visit_ty(tys, v)?;
    }
    ControlFlow::Continue(())
}

pub fn walk_variant_row<V: TyVisitor, R: TyResolver>(
    visitor: &mut V,
    tys: &TyInterner,
    resolver: &R,
    row: &VariantRow,
) -> ControlFlow<V::Break> {
    let flat = resolver.normalize_variant_row(row);
    visitor.visit_row_tail(flat.tail)?;
    for &p in flat.cases.values().flatten() {
        visitor.visit_ty(tys, p)?;
    }
    ControlFlow::Continue(())
}

pub fn walk_effect_row<V: TyVisitor, R: TyResolver>(
    visitor: &mut V,
    tys: &TyInterner,
    resolver: &R,
    row: &EffectRow,
) -> ControlFlow<V::Break> {
    let flat = resolver.normalize_effect_row(row);
    visitor.visit_effect_tail(flat.tail)?;
    if let Some(ask) = &flat.ask {
        visitor.visit_record_row(tys, ask)?;
    }
    if let Some(throw) = &flat.throw {
        visitor.visit_variant_row(tys, throw)?;
    }
    ControlFlow::Continue(())
}

pub fn walk_generic_arg<V: TyVisitor, R: TyResolver>(
    visitor: &mut V,
    tys: &TyInterner,
    resolver: &R,
    arg: &GenericArg,
) -> ControlFlow<V::Break> {
    match arg {
        GenericArg::Type(t) => visitor.visit_ty(tys, *t),
        GenericArg::RecordRow(r) => visitor.visit_record_row(tys, r),
        GenericArg::VariantRow(v) => visitor.visit_variant_row(tys, v),
        GenericArg::EffectRow(e) => visitor.visit_effect_row(tys, e),
        GenericArg::VariantAndEffect(v, e) => {
            visitor.visit_variant_row(tys, v)?;
            visitor.visit_effect_row(tys, e)
        }
        GenericArg::RowTail(tail) => match resolver.resolve_row_tail_arg(*tail) {
            GenericArg::RecordRow(r) => visitor.visit_record_row(tys, &r),
            GenericArg::VariantRow(v) => visitor.visit_variant_row(tys, &v),
            GenericArg::EffectRow(e) => visitor.visit_effect_row(tys, &e),
            GenericArg::VariantAndEffect(v, e) => {
                visitor.visit_variant_row(tys, &v)?;
                visitor.visit_effect_row(tys, &e)
            }
            GenericArg::RowTail(resolved_tail) => visitor.visit_row_tail(resolved_tail),
            GenericArg::Type(t) => visitor.visit_ty(tys, t),
        },
    }
}

/// Structural type transformer over [`TyInterner`].
pub trait TyFolder: Sized {
    fn fold_ty(&mut self, tys: &mut TyInterner, id: TyId) -> TyId {
        super_fold_ty(self, tys, id)
    }

    fn fold_record_row(&mut self, tys: &mut TyInterner, row: RecordRow) -> RecordRow {
        super_fold_record_row(self, tys, row)
    }

    fn fold_variant_row(&mut self, tys: &mut TyInterner, row: VariantRow) -> VariantRow {
        super_fold_variant_row(self, tys, row)
    }

    fn fold_effect_row(&mut self, tys: &mut TyInterner, row: EffectRow) -> EffectRow {
        super_fold_effect_row(self, tys, row)
    }

    fn fold_generic_arg(&mut self, tys: &mut TyInterner, arg: GenericArg) -> GenericArg {
        super_fold_generic_arg(self, tys, arg)
    }
}

pub fn super_fold_ty<F: TyFolder>(folder: &mut F, tys: &mut TyInterner, id: TyId) -> TyId {
    match tys.get(id).clone() {
        TyKind::Unit
        | TyKind::Never
        | TyKind::Bool
        | TyKind::Int
        | TyKind::Float
        | TyKind::BigInt
        | TyKind::String
        | TyKind::Unknown
        | TyKind::Param(_)
        | TyKind::Infer(_)
        | TyKind::Error => id,
        TyKind::Tuple(elems) => {
            let folded = elems.into_iter().map(|e| folder.fold_ty(tys, e)).collect();
            tys.alloc(TyKind::Tuple(folded))
        }
        TyKind::Array(elem) => {
            let folded = folder.fold_ty(tys, elem);
            tys.alloc(TyKind::Array(folded))
        }
        TyKind::Dict(k, v) => {
            let nk = folder.fold_ty(tys, k);
            let nv = folder.fold_ty(tys, v);
            tys.alloc(TyKind::Dict(nk, nv))
        }
        TyKind::Task { ok, err } => {
            let nok = folder.fold_ty(tys, ok);
            let nerr = folder.fold_ty(tys, err);
            tys.alloc(TyKind::Task { ok: nok, err: nerr })
        }
        TyKind::Record(row) => {
            let nr = folder.fold_record_row(tys, row);
            tys.alloc(TyKind::Record(nr))
        }
        TyKind::Variant(row) => {
            let nr = folder.fold_variant_row(tys, row);
            tys.alloc(TyKind::Variant(nr))
        }
        TyKind::Fn {
            is_async,
            params,
            ret,
            effects,
        } => {
            let np = params.into_iter().map(|p| folder.fold_ty(tys, p)).collect();
            let nr = folder.fold_ty(tys, ret);
            let neff = folder.fold_effect_row(tys, effects);
            tys.alloc(TyKind::Fn {
                is_async,
                params: np,
                ret: nr,
                effects: neff,
            })
        }
        TyKind::Opaque { def_id, args } => {
            let nargs = args
                .into_iter()
                .map(|a| folder.fold_generic_arg(tys, a))
                .collect();
            tys.alloc(TyKind::Opaque {
                def_id,
                args: nargs,
            })
        }
        TyKind::Extern { def_id, args } => {
            let nargs = args
                .into_iter()
                .map(|a| folder.fold_generic_arg(tys, a))
                .collect();
            tys.alloc(TyKind::Extern {
                def_id,
                args: nargs,
            })
        }
        TyKind::Alias { def_id, args } => {
            let nargs = args
                .into_iter()
                .map(|a| folder.fold_generic_arg(tys, a))
                .collect();
            tys.alloc(TyKind::Alias {
                def_id,
                args: nargs,
            })
        }
    }
}

pub fn super_fold_record_row<F: TyFolder>(
    folder: &mut F,
    tys: &mut TyInterner,
    row: RecordRow,
) -> RecordRow {
    let mut fields = fx_index_map();
    for (k, v) in row.fields {
        fields.insert(k, folder.fold_ty(tys, v));
    }
    RecordRow {
        fields,
        tail: row.tail,
    }
}

pub fn super_fold_variant_row<F: TyFolder>(
    folder: &mut F,
    tys: &mut TyInterner,
    row: VariantRow,
) -> VariantRow {
    let mut cases = fx_index_map();
    for (tag, payload) in row.cases {
        cases.insert(tag, payload.map(|p| folder.fold_ty(tys, p)));
    }
    VariantRow {
        cases,
        tail: row.tail,
    }
}

pub fn super_fold_effect_row<F: TyFolder>(
    folder: &mut F,
    tys: &mut TyInterner,
    row: EffectRow,
) -> EffectRow {
    EffectRow {
        ask: row.ask.map(|r| folder.fold_record_row(tys, r)),
        throw: row.throw.map(|v| folder.fold_variant_row(tys, v)),
        tail: row.tail,
        pinned_with_ctx: row.pinned_with_ctx,
    }
}

pub fn super_fold_generic_arg<F: TyFolder>(
    folder: &mut F,
    tys: &mut TyInterner,
    arg: GenericArg,
) -> GenericArg {
    match arg {
        GenericArg::Type(t) => GenericArg::Type(folder.fold_ty(tys, t)),
        GenericArg::RecordRow(r) => GenericArg::RecordRow(folder.fold_record_row(tys, r)),
        GenericArg::VariantRow(v) => GenericArg::VariantRow(folder.fold_variant_row(tys, v)),
        GenericArg::EffectRow(e) => GenericArg::EffectRow(folder.fold_effect_row(tys, e)),
        GenericArg::VariantAndEffect(v, e) => GenericArg::VariantAndEffect(
            folder.fold_variant_row(tys, v),
            folder.fold_effect_row(tys, e),
        ),
        GenericArg::RowTail(tail) => GenericArg::RowTail(tail),
    }
}

/// Substitutes generic type, record-row, variant-row, and effect-row parameters.
#[derive(Debug)]
pub struct TypeSubstituter<'a> {
    pub ty_map: &'a FxIndexMap<TypeParamId, TyId>,
    pub rec_map: &'a FxIndexMap<TypeParamId, RecordRow>,
    pub var_map: &'a FxIndexMap<TypeParamId, VariantRow>,
    pub eff_map: &'a FxIndexMap<TypeParamId, EffectRow>,
}

impl TyFolder for TypeSubstituter<'_> {
    fn fold_ty(&mut self, tys: &mut TyInterner, id: TyId) -> TyId {
        if let TyKind::Param(tp) = *tys.get(id) {
            return self.ty_map.get(&tp).copied().unwrap_or(id);
        }
        super_fold_ty(self, tys, id)
    }

    fn fold_record_row(&mut self, tys: &mut TyInterner, row: RecordRow) -> RecordRow {
        let mut out = super_fold_record_row(self, tys, row);
        if let RowTail::Param(tp) = out.tail
            && let Some(sub) = self.rec_map.get(&tp)
        {
            for (&k, &v) in &sub.fields {
                out.fields.entry(k).or_insert(v);
            }
            out.tail = sub.tail;
        }
        out
    }

    fn fold_variant_row(&mut self, tys: &mut TyInterner, row: VariantRow) -> VariantRow {
        let mut out = super_fold_variant_row(self, tys, row);
        if let RowTail::Param(tp) = out.tail
            && let Some(sub) = self.var_map.get(&tp)
        {
            for (&tag, &p) in &sub.cases {
                out.cases.entry(tag).or_insert(p);
            }
            out.tail = sub.tail;
        }
        out
    }

    fn fold_effect_row(&mut self, tys: &mut TyInterner, row: EffectRow) -> EffectRow {
        let mut out = super_fold_effect_row(self, tys, row);
        if let EffectTail::Param(tp) = out.tail
            && let Some(sub) = self.eff_map.get(&tp)
        {
            out.pinned_with_ctx |= sub.pinned_with_ctx;
            if let Some(sub_ask) = &sub.ask {
                match &mut out.ask {
                    Some(cur) => {
                        for (&k, &v) in &sub_ask.fields {
                            cur.fields.entry(k).or_insert(v);
                        }
                        if cur.tail == RowTail::Closed {
                            cur.tail = sub_ask.tail;
                        }
                    }
                    None => out.ask = Some(sub_ask.clone()),
                }
            }
            if let Some(sub_throw) = &sub.throw {
                match &mut out.throw {
                    Some(cur) => {
                        for (&k, &v) in &sub_throw.cases {
                            cur.cases.entry(k).or_insert(v);
                        }
                        if cur.tail == RowTail::Closed {
                            cur.tail = sub_throw.tail;
                        }
                    }
                    None => out.throw = Some(sub_throw.clone()),
                }
            }
            out.tail = sub.tail;
        }
        out
    }

    fn fold_generic_arg(&mut self, tys: &mut TyInterner, arg: GenericArg) -> GenericArg {
        match arg {
            GenericArg::RowTail(RowTail::Param(tp)) => {
                if let Some(sub) = self.rec_map.get(&tp) {
                    if sub.fields.is_empty() {
                        GenericArg::RowTail(sub.tail)
                    } else {
                        GenericArg::RecordRow(sub.clone())
                    }
                } else if let (Some(vsub), Some(esub)) =
                    (self.var_map.get(&tp), self.eff_map.get(&tp))
                {
                    GenericArg::VariantAndEffect(vsub.clone(), esub.clone())
                } else if let Some(sub) = self.var_map.get(&tp) {
                    if sub.cases.is_empty() {
                        GenericArg::RowTail(sub.tail)
                    } else {
                        GenericArg::VariantRow(sub.clone())
                    }
                } else if let Some(sub) = self.eff_map.get(&tp) {
                    GenericArg::EffectRow(sub.clone())
                } else {
                    GenericArg::RowTail(RowTail::Param(tp))
                }
            }
            other => super_fold_generic_arg(self, tys, other),
        }
    }
}

/// [`TyFolder`] normalizing every nested inference link via a [`TyResolver`], with cycle guard.
#[derive(Debug)]
pub struct NormalizeFolder<'a, R: TyResolver> {
    resolver: &'a R,
    seen: FxIndexSet<TyId>,
}

impl<'a, R: TyResolver> NormalizeFolder<'a, R> {
    #[must_use]
    pub fn new(resolver: &'a R) -> Self {
        Self {
            resolver,
            seen: fx_index_set(),
        }
    }
}

impl<R: TyResolver> TyFolder for NormalizeFolder<'_, R> {
    fn fold_ty(&mut self, tys: &mut TyInterner, id: TyId) -> TyId {
        let id = self.resolver.resolve_ty(tys, id);
        if !self.seen.insert(id) {
            return id;
        }
        let out = super_fold_ty(self, tys, id);
        self.seen.shift_remove(&id);
        out
    }

    fn fold_record_row(&mut self, tys: &mut TyInterner, row: RecordRow) -> RecordRow {
        let flat = self.resolver.normalize_record_row(&row);
        super_fold_record_row(self, tys, flat)
    }

    fn fold_variant_row(&mut self, tys: &mut TyInterner, row: VariantRow) -> VariantRow {
        let flat = self.resolver.normalize_variant_row(&row);
        super_fold_variant_row(self, tys, flat)
    }

    fn fold_effect_row(&mut self, tys: &mut TyInterner, row: EffectRow) -> EffectRow {
        let flat = self.resolver.normalize_effect_row(&row);
        super_fold_effect_row(self, tys, flat)
    }

    fn fold_generic_arg(&mut self, tys: &mut TyInterner, arg: GenericArg) -> GenericArg {
        match arg {
            GenericArg::RowTail(tail) => match self.resolver.resolve_row_tail_arg(tail) {
                GenericArg::RecordRow(r) => {
                    let folded = self.fold_record_row(tys, r);
                    if folded.fields.is_empty() {
                        GenericArg::RowTail(folded.tail)
                    } else {
                        GenericArg::RecordRow(folded)
                    }
                }
                GenericArg::VariantRow(v) => {
                    let folded = self.fold_variant_row(tys, v);
                    if folded.cases.is_empty() {
                        GenericArg::RowTail(folded.tail)
                    } else {
                        GenericArg::VariantRow(folded)
                    }
                }
                other => super_fold_generic_arg(self, tys, other),
            },
            other => super_fold_generic_arg(self, tys, other),
        }
    }
}
