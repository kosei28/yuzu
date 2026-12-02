//! Depth-bounded structural canonical keys (`CanonTy` / `CanonArg`) for coinductive recursion
//! guards, cycle detection, and comptime specialization caches.

use yuzu_base::Symbol;
use yuzu_resolve::{DefId, TypeParamId};

use crate::ty::fold::TyResolver;
use crate::ty::{
    EffectTail, GenericArg, RecordRow, RowTail, TyId, TyInterner, TyKind, TyVarId, VariantRow,
};

/// Canonical record row fields + tail used inside [`CanonTy`].
pub type CanonRecordRow = (Vec<(Symbol, CanonTy)>, RowTail);

/// Canonical variant row cases + tail used inside [`CanonTy`].
pub type CanonVariantRow = (Vec<(Symbol, Option<CanonTy>)>, RowTail);

/// Depth-bounded structural canonical key for coinductive recursion checks and cache keys.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CanonTy {
    Unit,
    Never,
    Bool,
    Int,
    Float,
    BigInt,
    String,
    Tuple(Vec<CanonTy>),
    Array(Box<CanonTy>),
    Dict(Box<CanonTy>, Box<CanonTy>),
    Task(Box<CanonTy>, Box<CanonTy>),
    Record(Vec<(Symbol, CanonTy)>, RowTail),
    Variant(Vec<(Symbol, Option<CanonTy>)>, RowTail),
    Fn(
        bool,
        Vec<CanonTy>,
        Box<CanonTy>,
        Option<CanonRecordRow>,
        Option<CanonVariantRow>,
        EffectTail,
        bool,
    ),
    Opaque(DefId, Vec<CanonArg>),
    Extern(DefId, Vec<CanonArg>),
    Alias(DefId, Vec<CanonArg>),
    Unknown,
    Param(TypeParamId),
    Infer(TyVarId),
    Error,
    DepthCap,
}

/// Structural canonical key for a [`GenericArg`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CanonArg {
    Type(CanonTy),
    RecordRow(Vec<(Symbol, CanonTy)>, RowTail),
    VariantRow(Vec<(Symbol, Option<CanonTy>)>, RowTail),
    EffectRow(
        Option<CanonRecordRow>,
        Option<CanonVariantRow>,
        EffectTail,
        bool,
    ),
    VariantAndEffect(
        CanonVariantRow,
        Option<CanonRecordRow>,
        Option<CanonVariantRow>,
        EffectTail,
        bool,
    ),
    RowTail(RowTail),
}

impl CanonTy {
    /// Returns `true` if any subtree was truncated by `max_depth`.
    #[must_use]
    pub fn has_depth_cap(&self) -> bool {
        match self {
            Self::DepthCap => true,
            Self::Tuple(es) => es.iter().any(Self::has_depth_cap),
            Self::Array(e) => e.has_depth_cap(),
            Self::Dict(k, v) | Self::Task(k, v) => k.has_depth_cap() || v.has_depth_cap(),
            Self::Record(fs, _) => fs.iter().any(|(_, t)| t.has_depth_cap()),
            Self::Variant(cs, _) => cs
                .iter()
                .any(|(_, p)| p.as_ref().is_some_and(Self::has_depth_cap)),
            Self::Fn(_, ps, r, ask, throw, _, _) => {
                ps.iter().any(Self::has_depth_cap)
                    || r.has_depth_cap()
                    || ask
                        .as_ref()
                        .is_some_and(|(fs, _)| fs.iter().any(|(_, t)| t.has_depth_cap()))
                    || throw.as_ref().is_some_and(|(cs, _)| {
                        cs.iter()
                            .any(|(_, p)| p.as_ref().is_some_and(Self::has_depth_cap))
                    })
            }
            Self::Opaque(_, args) | Self::Extern(_, args) | Self::Alias(_, args) => {
                args.iter().any(CanonArg::has_depth_cap)
            }
            Self::Unit
            | Self::Never
            | Self::Bool
            | Self::Int
            | Self::Float
            | Self::BigInt
            | Self::String
            | Self::Unknown
            | Self::Param(_)
            | Self::Infer(_)
            | Self::Error => false,
        }
    }
}

impl CanonArg {
    #[must_use]
    pub fn has_depth_cap(&self) -> bool {
        match self {
            Self::Type(t) => t.has_depth_cap(),
            Self::RecordRow(fs, _) => fs.iter().any(|(_, t)| t.has_depth_cap()),
            Self::VariantRow(cs, _) => cs
                .iter()
                .any(|(_, p)| p.as_ref().is_some_and(CanonTy::has_depth_cap)),
            Self::EffectRow(ask, throw, _, _) => {
                ask.as_ref()
                    .is_some_and(|(fs, _)| fs.iter().any(|(_, t)| t.has_depth_cap()))
                    || throw.as_ref().is_some_and(|(cs, _)| {
                        cs.iter()
                            .any(|(_, p)| p.as_ref().is_some_and(CanonTy::has_depth_cap))
                    })
            }
            Self::VariantAndEffect((vcs, _), ask, throw, _, _) => {
                vcs.iter()
                    .any(|(_, p)| p.as_ref().is_some_and(CanonTy::has_depth_cap))
                    || ask
                        .as_ref()
                        .is_some_and(|(fs, _)| fs.iter().any(|(_, t)| t.has_depth_cap()))
                    || throw.as_ref().is_some_and(|(cs, _)| {
                        cs.iter()
                            .any(|(_, p)| p.as_ref().is_some_and(CanonTy::has_depth_cap))
                    })
            }
            Self::RowTail(_) => false,
        }
    }
}

/// Compute a depth-bounded canonical key using `resolver`, returning `(key, truncated)`.
#[must_use]
pub fn canonicalize_ty<R: TyResolver>(
    tys: &TyInterner,
    resolver: &R,
    id: TyId,
    max_depth: u32,
) -> (CanonTy, bool) {
    let mut truncated = false;
    let canon = canonicalize_ty_inner(tys, resolver, id, max_depth, &mut truncated);
    (canon, truncated)
}

fn canonicalize_ty_inner<R: TyResolver>(
    tys: &TyInterner,
    resolver: &R,
    id: TyId,
    max_depth: u32,
    truncated: &mut bool,
) -> CanonTy {
    if max_depth == 0 {
        *truncated = true;
        return CanonTy::DepthCap;
    }
    let id = resolver.resolve_ty(tys, id);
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
                .map(|&e| canonicalize_ty_inner(tys, resolver, e, next, truncated))
                .collect(),
        ),
        TyKind::Array(e) => CanonTy::Array(Box::new(canonicalize_ty_inner(
            tys, resolver, *e, next, truncated,
        ))),
        TyKind::Dict(k, v) => CanonTy::Dict(
            Box::new(canonicalize_ty_inner(tys, resolver, *k, next, truncated)),
            Box::new(canonicalize_ty_inner(tys, resolver, *v, next, truncated)),
        ),
        TyKind::Task { ok, err } => CanonTy::Task(
            Box::new(canonicalize_ty_inner(tys, resolver, *ok, next, truncated)),
            Box::new(canonicalize_ty_inner(tys, resolver, *err, next, truncated)),
        ),
        TyKind::Record(row) => {
            let (fs, tail) = canonicalize_record_row(tys, resolver, row, next, truncated);
            CanonTy::Record(fs, tail)
        }
        TyKind::Variant(row) => {
            let (cs, tail) = canonicalize_variant_row(tys, resolver, row, next, truncated);
            CanonTy::Variant(cs, tail)
        }
        TyKind::Fn {
            is_async,
            params,
            ret,
            effects,
        } => {
            let eff = resolver.normalize_effect_row(effects);
            let ask_canon = eff
                .ask
                .as_ref()
                .map(|r| canonicalize_record_row(tys, resolver, r, next, truncated));
            let throw_canon = eff
                .throw
                .as_ref()
                .map(|v| canonicalize_variant_row(tys, resolver, v, next, truncated));
            CanonTy::Fn(
                *is_async,
                params
                    .iter()
                    .map(|&p| canonicalize_ty_inner(tys, resolver, p, next, truncated))
                    .collect(),
                Box::new(canonicalize_ty_inner(tys, resolver, *ret, next, truncated)),
                ask_canon,
                throw_canon,
                eff.tail,
                eff.pinned_with_ctx,
            )
        }
        TyKind::Opaque { def_id, args } => CanonTy::Opaque(
            *def_id,
            canonicalize_args(tys, resolver, args, next, truncated),
        ),
        TyKind::Extern { def_id, args } => CanonTy::Extern(
            *def_id,
            canonicalize_args(tys, resolver, args, next, truncated),
        ),
        TyKind::Alias { def_id, args } => CanonTy::Alias(
            *def_id,
            canonicalize_args(tys, resolver, args, next, truncated),
        ),
        TyKind::Unknown => CanonTy::Unknown,
        TyKind::Param(tp) => CanonTy::Param(*tp),
        TyKind::Infer(v) => CanonTy::Infer(*v),
        TyKind::Error => CanonTy::Error,
    }
}

fn canonicalize_record_row<R: TyResolver>(
    tys: &TyInterner,
    resolver: &R,
    row: &RecordRow,
    depth: u32,
    truncated: &mut bool,
) -> CanonRecordRow {
    let flat = resolver.normalize_record_row(row);
    let mut fs: Vec<(Symbol, CanonTy)> = flat
        .fields
        .iter()
        .map(|(&k, &v)| (k, canonicalize_ty_inner(tys, resolver, v, depth, truncated)))
        .collect();
    fs.sort_by_key(|(k, _)| *k);
    (fs, flat.tail)
}

fn canonicalize_variant_row<R: TyResolver>(
    tys: &TyInterner,
    resolver: &R,
    row: &VariantRow,
    depth: u32,
    truncated: &mut bool,
) -> CanonVariantRow {
    let flat = resolver.normalize_variant_row(row);
    let mut cs: Vec<(Symbol, Option<CanonTy>)> = flat
        .cases
        .iter()
        .map(|(&k, &p)| {
            (
                k,
                p.map(|t| canonicalize_ty_inner(tys, resolver, t, depth, truncated)),
            )
        })
        .collect();
    cs.sort_by_key(|(k, _)| *k);
    (cs, flat.tail)
}

fn canonicalize_args<R: TyResolver>(
    tys: &TyInterner,
    resolver: &R,
    args: &[GenericArg],
    depth: u32,
    truncated: &mut bool,
) -> Vec<CanonArg> {
    args.iter()
        .map(|a| match a {
            GenericArg::Type(t) => {
                CanonArg::Type(canonicalize_ty_inner(tys, resolver, *t, depth, truncated))
            }
            GenericArg::RecordRow(r) => {
                let (fs, tail) = canonicalize_record_row(tys, resolver, r, depth, truncated);
                CanonArg::RecordRow(fs, tail)
            }
            GenericArg::VariantRow(v) => {
                let (cs, tail) = canonicalize_variant_row(tys, resolver, v, depth, truncated);
                CanonArg::VariantRow(cs, tail)
            }
            GenericArg::EffectRow(e) => {
                let flat = resolver.normalize_effect_row(e);
                let ask = flat
                    .ask
                    .as_ref()
                    .map(|r| canonicalize_record_row(tys, resolver, r, depth, truncated));
                let throw = flat
                    .throw
                    .as_ref()
                    .map(|v| canonicalize_variant_row(tys, resolver, v, depth, truncated));
                CanonArg::EffectRow(ask, throw, flat.tail, flat.pinned_with_ctx)
            }
            GenericArg::VariantAndEffect(v, e) => {
                let vrow = canonicalize_variant_row(tys, resolver, v, depth, truncated);
                let flat = resolver.normalize_effect_row(e);
                let ask = flat
                    .ask
                    .as_ref()
                    .map(|r| canonicalize_record_row(tys, resolver, r, depth, truncated));
                let throw = flat
                    .throw
                    .as_ref()
                    .map(|vr| canonicalize_variant_row(tys, resolver, vr, depth, truncated));
                CanonArg::VariantAndEffect(vrow, ask, throw, flat.tail, flat.pinned_with_ctx)
            }
            GenericArg::RowTail(t) => match resolver.resolve_row_tail_arg(*t) {
                GenericArg::RecordRow(r) => {
                    let (fs, tail) = canonicalize_record_row(tys, resolver, &r, depth, truncated);
                    CanonArg::RecordRow(fs, tail)
                }
                GenericArg::VariantRow(v) => {
                    let (cs, tail) = canonicalize_variant_row(tys, resolver, &v, depth, truncated);
                    CanonArg::VariantRow(cs, tail)
                }
                GenericArg::EffectRow(e) => {
                    let flat = resolver.normalize_effect_row(&e);
                    let ask = flat
                        .ask
                        .as_ref()
                        .map(|r| canonicalize_record_row(tys, resolver, r, depth, truncated));
                    let throw = flat
                        .throw
                        .as_ref()
                        .map(|v| canonicalize_variant_row(tys, resolver, v, depth, truncated));
                    CanonArg::EffectRow(ask, throw, flat.tail, flat.pinned_with_ctx)
                }
                GenericArg::VariantAndEffect(v, e) => {
                    let vrow = canonicalize_variant_row(tys, resolver, &v, depth, truncated);
                    let flat = resolver.normalize_effect_row(&e);
                    let ask = flat
                        .ask
                        .as_ref()
                        .map(|r| canonicalize_record_row(tys, resolver, r, depth, truncated));
                    let throw = flat
                        .throw
                        .as_ref()
                        .map(|vr| canonicalize_variant_row(tys, resolver, vr, depth, truncated));
                    CanonArg::VariantAndEffect(vrow, ask, throw, flat.tail, flat.pinned_with_ctx)
                }
                GenericArg::RowTail(rt) => CanonArg::RowTail(rt),
                GenericArg::Type(ty) => {
                    CanonArg::Type(canonicalize_ty_inner(tys, resolver, ty, depth, truncated))
                }
            },
        })
        .collect()
}
