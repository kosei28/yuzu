//! Rémy Row Unification with Lacks constraints, opaque type transparency, and coinductive
//! equi-recursive alias/opaque unification.

mod coinductive;
mod effect;
mod row;
mod vars;

use std::ops::ControlFlow;

use yuzu_base::{FxIndexMap, FxIndexSet, Interner, Span, Symbol, fx_index_map, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_resolve::{ScopeOwner, TypeParamId};

use crate::ty::{
    CanonTy, EffVarId, EffectRow, EffectTail, GenericArg, NormalizeFolder, RecordRow, RowKind,
    RowTail, RowVarId, TyFolder, TyId, TyInterner, TyKind, TyResolver, TyVarId, TyVisitor,
    VariantRow, canonicalize_ty, walk_effect_row, walk_generic_arg, walk_record_row, walk_ty,
    walk_variant_row,
};

use self::vars::VarStore;
pub use self::vars::{RowLacksConflict, VarSnapshot};

/// Ambient scope context passed to [`UnifyTable::unify`].
#[derive(Copy, Clone, Debug)]
pub struct UnifyCtx<'a> {
    pub interner: &'a Interner,
    pub transparent_scopes: &'a FxIndexSet<ScopeOwner>,
    pub param_lacks: &'a FxIndexMap<TypeParamId, FxIndexSet<Symbol>>,
}

/// Key for coinductive recursion guards, tracking ABI-strictness context (`in_container`, `fn_depth.min(2)`)
/// so a coinductive assumption entered before strict ABI checking never bypasses deeper `E0401` checks.
pub(super) type ActivePairKey = (CanonTy, CanonTy, bool, u8);

/// Per-expression scope for order-independent effect joining across call arguments, array elements,
/// `if` branches, `match` arms, and `try` body/arms.
#[derive(Clone, Debug, Default)]
struct EffectJoinFrame {
    ty_watermark: u32,
    owned_ty: FxIndexSet<TyVarId>,
    eff_watermark: u32,
    owned_eff: FxIndexSet<EffVarId>,
    deferred_close: Vec<EffVarId>,
}

/// Union-Find unification engine for types (`?T`), Rémy rows (`..?r` / `..?v`), and effect rows (`..?e`).
#[derive(Clone, Debug, Default)]
pub struct UnifyTable {
    vars: VarStore,
    active_pairs: FxIndexSet<ActivePairKey>,
    unfold_depth: u32,
    /// Non-zero when unifying inside an existing compound container (Record/Tuple/Array/Variant/etc.),
    /// where `Pure` vs `WithCtx` function ABI coercion cannot insert an adapter.
    container_depth: u32,
    /// Nesting depth of `TyKind::Fn` currently being unified (`0` = top-level fn, `1` = direct
    /// param/return fn adaptable via `EffectAdapt`, `>= 2` = deeply nested fn not adaptable).
    fn_depth: u32,
    effect_join_stack: Vec<EffectJoinFrame>,
}

impl TyResolver for UnifyTable {
    fn resolve_ty(&self, tys: &TyInterner, id: TyId) -> TyId {
        self.vars.resolve_ty(tys, id)
    }

    fn normalize_record_row(&self, row: &RecordRow) -> RecordRow {
        self.vars.normalize_record_row(row)
    }

    fn normalize_variant_row(&self, row: &VariantRow) -> VariantRow {
        self.vars.normalize_variant_row(row)
    }

    fn normalize_effect_row(&self, row: &EffectRow) -> EffectRow {
        self.vars.normalize_effect_row(row)
    }

    fn resolve_row_tail_arg(&self, tail: RowTail) -> GenericArg {
        self.vars.resolve_row_tail_arg(tail)
    }
}

#[derive(Copy, Clone, Debug)]
enum OccursTarget {
    Ty(TyVarId),
    Row(RowVarId),
    Eff(EffVarId),
}

struct OccursVisitor<'a> {
    table: &'a UnifyTable,
    target: OccursTarget,
    seen_tys: FxIndexSet<TyId>,
}

impl<'a> OccursVisitor<'a> {
    fn new(table: &'a UnifyTable, target: OccursTarget) -> Self {
        Self {
            table,
            target,
            seen_tys: fx_index_set(),
        }
    }
}

impl TyVisitor for OccursVisitor<'_> {
    type Break = ();

    fn visit_ty(&mut self, tys: &TyInterner, id: TyId) -> ControlFlow<()> {
        let id = self.table.resolve(tys, id);
        if !self.seen_tys.insert(id) {
            return ControlFlow::Continue(());
        }
        if let (OccursTarget::Ty(needle), TyKind::Infer(v)) = (self.target, tys.get(id))
            && *v == needle
        {
            return ControlFlow::Break(());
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

    fn visit_row_tail(&mut self, tail: RowTail) -> ControlFlow<()> {
        if let (OccursTarget::Row(needle), RowTail::Infer(rv)) = (self.target, tail)
            && rv == needle
        {
            return ControlFlow::Break(());
        }
        ControlFlow::Continue(())
    }

    fn visit_effect_tail(&mut self, tail: EffectTail) -> ControlFlow<()> {
        if let (OccursTarget::Eff(needle), EffectTail::Infer(ev)) = (self.target, tail)
            && ev == needle
        {
            return ControlFlow::Break(());
        }
        ControlFlow::Continue(())
    }
}

impl UnifyTable {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    #[must_use]
    pub fn snapshot(&self) -> VarSnapshot {
        self.vars.snapshot()
    }

    pub fn rollback(&mut self, snap: VarSnapshot) {
        self.vars.rollback(snap);
    }

    pub fn fresh_var(&mut self, tys: &mut TyInterner) -> TyId {
        self.vars.fresh_ty_var(tys)
    }

    pub fn fresh_row_var(&mut self, kind: RowKind, lacks: FxIndexSet<Symbol>) -> RowVarId {
        self.vars.fresh_row_var(kind, lacks)
    }

    pub fn fresh_eff_var(&mut self) -> EffVarId {
        self.vars.fresh_eff_var(false, false)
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

    /// Close an unbound record row variable `rv` (links its remaining open tail to `RowTail::Closed`).
    pub fn close_record_row_var(&mut self, rv: RowVarId) {
        self.vars.close_record_row_var(rv);
    }

    /// Close an unbound variant row variable `rv` (links its remaining open tail to `RowTail::Closed`).
    pub fn close_variant_row_var(&mut self, rv: RowVarId) {
        self.vars.close_variant_row_var(rv);
    }

    /// Add a lacks label to a row variable, following any existing link chain to its current
    /// unbound tail and reporting a conflict if the label is already present or reaches a
    /// rigid polymorphic row parameter tail.
    pub fn add_row_lacks(&mut self, var: RowVarId, label: Symbol) -> Result<(), RowLacksConflict> {
        self.vars.add_row_lacks(var, label)
    }

    /// Inspect lacks labels on an unbound row variable.
    #[must_use]
    pub fn row_lacks(&self, var: RowVarId) -> FxIndexSet<Symbol> {
        self.vars.row_lacks(var)
    }

    /// Follow type inference links to the representative [`TyId`].
    #[must_use]
    pub fn resolve(&self, tys: &TyInterner, id: TyId) -> TyId {
        self.vars.resolve_ty(tys, id)
    }

    /// Flatten linked row variables in a [`RecordRow`] into a single normalized row.
    #[must_use]
    pub fn normalize_record_row(&self, row: &RecordRow) -> RecordRow {
        self.vars.normalize_record_row(row)
    }

    /// Flatten linked row variables in a [`VariantRow`] into a single normalized row.
    #[must_use]
    pub fn normalize_variant_row(&self, row: &VariantRow) -> VariantRow {
        self.vars.normalize_variant_row(row)
    }

    /// Compute a depth-bounded structural canonical key with all inference links resolved.
    #[must_use]
    pub fn canonical_ty(&self, tys: &TyInterner, id: TyId, max_depth: u32) -> CanonTy {
        canonicalize_ty(tys, self, id, max_depth).0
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
        let (canon, truncated) = canonicalize_ty(tys, self, id, max_depth);
        (!truncated).then_some(canon)
    }

    /// Recursively normalize all nested type and row inference links inside `id`.
    pub fn normalize(&self, tys: &mut TyInterner, id: TyId) -> TyId {
        let mut folder = NormalizeFolder::new(self);
        folder.fold_ty(tys, id)
    }

    pub(super) fn occurs_ty(&self, tys: &TyInterner, needle: TyVarId, ty: TyId) -> bool {
        OccursVisitor::new(self, OccursTarget::Ty(needle))
            .visit_ty(tys, ty)
            .is_break()
    }

    pub(super) fn occurs_row(&self, tys: &TyInterner, needle: RowVarId, ty: TyId) -> bool {
        OccursVisitor::new(self, OccursTarget::Row(needle))
            .visit_ty(tys, ty)
            .is_break()
    }

    pub(super) fn occurs_eff_in_row(
        &self,
        tys: &TyInterner,
        needle: EffVarId,
        row: &EffectRow,
    ) -> bool {
        OccursVisitor::new(self, OccursTarget::Eff(needle))
            .visit_effect_row(tys, row)
            .is_break()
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

        if matches!(tys.get(a), TyKind::Error) || matches!(tys.get(b), TyKind::Error) {
            return;
        }

        // Unfold `TyKind::Alias` lazily (1 step) with exact canonical coinductive guard + depth cap.
        if let TyKind::Alias { def_id, args } = tys.get(a).clone()
            && let Some(info) = tys.alias_defs.get(&def_id).cloned()
        {
            self.with_coinductive_unfold(tys, a, b, span, diagnostics, |t, tys, diags| {
                let expanded = tys.substitute(info.target, &info.type_params, &args);
                t.unify(tys, ctx, expanded, b, span, diags);
            });
            return;
        }
        if let TyKind::Alias { def_id, args } = tys.get(b).clone()
            && let Some(info) = tys.alias_defs.get(&def_id).cloned()
        {
            self.with_coinductive_unfold(tys, a, b, span, diagnostics, |t, tys, diags| {
                let expanded = tys.substitute(info.target, &info.type_params, &args);
                t.unify(tys, ctx, a, expanded, span, diags);
            });
            return;
        }

        // Bind inference variables before transparent `opaque type` expansion so generic/comptime
        // calls inside an opaque type's defining module preserve nominal opaque identity.
        if let TyKind::Infer(v) = tys.get(a).clone() {
            if self.occurs_ty(tys, v, b) {
                diagnostics.push(
                    Diagnostic::error(ErrorCode::E0302, "infinite type detected (occurs check)")
                        .with_primary_label(span, "cyclic type inference"),
                );
            } else {
                self.link_expected_ty_var(tys, v, b);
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
                self.vars.link_ty_var(v, a);
            }
            return;
        }

        // Transparent opaque expansion inside defining module or descendant inline `mod`.
        if let TyKind::Opaque { def_id, args } = tys.get(a).clone()
            && let Some(info) = tys.opaque_defs.get(&def_id).cloned()
            && ctx.transparent_scopes.contains(&info.owner)
        {
            self.with_coinductive_unfold(tys, a, b, span, diagnostics, |t, tys, diags| {
                let expanded = tys.substitute(info.underlying, &info.type_params, &args);
                t.unify(tys, ctx, expanded, b, span, diags);
            });
            return;
        }
        if let TyKind::Opaque { def_id, args } = tys.get(b).clone()
            && let Some(info) = tys.opaque_defs.get(&def_id).cloned()
            && ctx.transparent_scopes.contains(&info.owner)
        {
            self.with_coinductive_unfold(tys, a, b, span, diagnostics, |t, tys, diags| {
                let expanded = tys.substitute(info.underlying, &info.type_params, &args);
                t.unify(tys, ctx, a, expanded, span, diags);
            });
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
            // `Never` is equivalent to the empty closed variant `[]` (and closes an empty open `[..?v]`).
            (TyKind::Never, TyKind::Variant(v)) | (TyKind::Variant(v), TyKind::Never) => {
                let flat = self.normalize_variant_row(&v);
                if flat.cases.is_empty() && flat.tail == RowTail::Closed {
                    // Exact match.
                } else if flat.cases.is_empty()
                    && let RowTail::Infer(rv) = flat.tail
                {
                    self.vars
                        .link_variant_row_var(rv, VariantRow::closed(fx_index_map()));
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
                self.with_container_depth(|t| {
                    for (x1, x2) in a1.into_iter().zip(a2) {
                        t.unify_generic_arg(tys, ctx, x1, x2, span, diagnostics);
                    }
                });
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
                self.with_container_depth(|t| {
                    for (x1, x2) in a1.into_iter().zip(a2) {
                        t.unify_generic_arg(tys, ctx, x1, x2, span, diagnostics);
                    }
                });
            }
            (TyKind::Array(e1), TyKind::Array(e2)) => {
                self.with_container_depth(|t| t.unify(tys, ctx, e1, e2, span, diagnostics));
            }
            (TyKind::Dict(k1, v1), TyKind::Dict(k2, v2)) => {
                self.with_container_depth(|t| {
                    t.unify(tys, ctx, k1, k2, span, diagnostics);
                    t.unify(tys, ctx, v1, v2, span, diagnostics);
                });
            }
            (TyKind::Task { ok: o1, err: e1 }, TyKind::Task { ok: o2, err: e2 }) => {
                self.with_container_depth(|t| {
                    t.unify(tys, ctx, o1, o2, span, diagnostics);
                    t.unify(tys, ctx, e1, e2, span, diagnostics);
                });
            }
            (TyKind::Tuple(t1), TyKind::Tuple(t2)) if t1.len() == t2.len() => {
                self.with_container_depth(|t| {
                    for (e1, e2) in t1.into_iter().zip(t2) {
                        t.unify(tys, ctx, e1, e2, span, diagnostics);
                    }
                });
            }
            (TyKind::Record(r1), TyKind::Record(r2)) => {
                self.with_container_depth(|t| {
                    t.unify_record_rows(tys, ctx, &r1, &r2, span, diagnostics);
                });
            }
            (TyKind::Variant(v1), TyKind::Variant(v2)) => {
                self.with_container_depth(|t| {
                    t.unify_variant_rows(tys, ctx, &v1, &v2, span, diagnostics);
                });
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
                // Inside an existing compound container or deeply nested function (`fn_depth >= 2`),
                // `Pure` vs `WithCtx` function ABI cannot be silently adapted in place.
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
                self.with_fn_depth(|t| {
                    // Contravariant parameters (`expected_param <: actual_param`).
                    for (x1, x2) in p1.into_iter().zip(p2) {
                        t.unify(tys, ctx, x2, x1, span, diagnostics);
                    }
                    // Covariant return type.
                    t.unify(tys, ctx, r1, r2, span, diagnostics);
                });
                // Covariant effect row (`actual ⊆ expected`).
                self.unify_effect_rows(tys, ctx, &e1, &e2, span, diagnostics);
            }
            _ => {
                self.emit_mismatch(tys, interner, a, b, span, diagnostics);
            }
        }
    }

    fn unify_generic_effect_rows(
        &mut self,
        tys: &mut TyInterner,
        ctx: UnifyCtx<'_>,
        e1: &EffectRow,
        e2: &EffectRow,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let e1_norm = self.normalize_effect_row(e1);
        let e2_norm = self.normalize_effect_row(e2);
        if self.is_effect_row_abi_committed(&e1_norm)
            && self.is_effect_row_abi_committed(&e2_norm)
            && self.effect_row_abi(&e1_norm) != self.effect_row_abi(&e2_norm)
        {
            diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0401,
                    "cannot coerce function Effect ABI (`Pure` vs `Ask`/`..E`) inside a generic container",
                )
                .with_primary_label(span, "incompatible effect row ABI"),
            );
        }
        self.unify_effect_rows(tys, ctx, e1, e2, span, diagnostics);
        self.unify_effect_rows(tys, ctx, e2, e1, span, diagnostics);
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
            (GenericArg::EffectRow(e1), GenericArg::EffectRow(e2)) => {
                self.unify_generic_effect_rows(tys, ctx, &e1, &e2, span, diagnostics);
            }
            (GenericArg::VariantAndEffect(v1, e1), GenericArg::VariantAndEffect(v2, e2)) => {
                self.unify_variant_rows(tys, ctx, &v1, &v2, span, diagnostics);
                self.unify_generic_effect_rows(tys, ctx, &e1, &e2, span, diagnostics);
            }
            (GenericArg::VariantAndEffect(v1, _), GenericArg::VariantRow(v2)) => {
                self.unify_variant_rows(tys, ctx, &v1, &v2, span, diagnostics);
            }
            (GenericArg::VariantRow(v1), GenericArg::VariantAndEffect(v2, _)) => {
                self.unify_variant_rows(tys, ctx, &v1, &v2, span, diagnostics);
            }
            (GenericArg::VariantAndEffect(_, e1), GenericArg::EffectRow(e2)) => {
                self.unify_generic_effect_rows(tys, ctx, &e1, &e2, span, diagnostics);
            }
            (GenericArg::EffectRow(e1), GenericArg::VariantAndEffect(_, e2)) => {
                self.unify_generic_effect_rows(tys, ctx, &e1, &e2, span, diagnostics);
            }
            (GenericArg::VariantAndEffect(v1, e1), GenericArg::RowTail(t2)) => {
                if matches!(t2, RowTail::Infer(rv) if self.vars.row_var_kind(rv) != RowKind::Variant)
                {
                    diagnostics.push(
                        Diagnostic::error(ErrorCode::E0300, "generic argument kind mismatch")
                            .with_primary_label(span, "incompatible generic arguments"),
                    );
                } else {
                    self.unify_variant_rows(
                        tys,
                        ctx,
                        &v1,
                        &VariantRow::open(fx_index_map(), t2),
                        span,
                        diagnostics,
                    );
                    if !matches!(t2, RowTail::Infer(_)) {
                        let et = match t2 {
                            RowTail::Closed => EffectTail::Closed,
                            RowTail::Param(p) => EffectTail::Param(p),
                            RowTail::Error | RowTail::Infer(_) => EffectTail::Error,
                        };
                        self.unify_generic_effect_rows(
                            tys,
                            ctx,
                            &e1,
                            &EffectRow::new(None, None, et),
                            span,
                            diagnostics,
                        );
                    }
                }
            }
            (GenericArg::RowTail(t1), GenericArg::VariantAndEffect(v2, e2)) => {
                if matches!(t1, RowTail::Infer(rv) if self.vars.row_var_kind(rv) != RowKind::Variant)
                {
                    diagnostics.push(
                        Diagnostic::error(ErrorCode::E0300, "generic argument kind mismatch")
                            .with_primary_label(span, "incompatible generic arguments"),
                    );
                } else {
                    self.unify_variant_rows(
                        tys,
                        ctx,
                        &VariantRow::open(fx_index_map(), t1),
                        &v2,
                        span,
                        diagnostics,
                    );
                    if !matches!(t1, RowTail::Infer(_)) {
                        let et = match t1 {
                            RowTail::Closed => EffectTail::Closed,
                            RowTail::Param(p) => EffectTail::Param(p),
                            RowTail::Error | RowTail::Infer(_) => EffectTail::Error,
                        };
                        self.unify_generic_effect_rows(
                            tys,
                            ctx,
                            &EffectRow::new(None, None, et),
                            &e2,
                            span,
                            diagnostics,
                        );
                    }
                }
            }
            (GenericArg::RowTail(t1), GenericArg::EffectRow(e2)) => {
                let et = match t1 {
                    RowTail::Closed => EffectTail::Closed,
                    RowTail::Param(p) => EffectTail::Param(p),
                    RowTail::Infer(_) | RowTail::Error => EffectTail::Error,
                };
                if et == EffectTail::Error && matches!(t1, RowTail::Infer(_)) {
                    diagnostics.push(
                        Diagnostic::error(ErrorCode::E0300, "generic argument kind mismatch")
                            .with_primary_label(span, "incompatible generic arguments"),
                    );
                } else {
                    let e1 = EffectRow::new(None, None, et);
                    self.unify_generic_effect_rows(tys, ctx, &e1, &e2, span, diagnostics);
                }
            }
            (GenericArg::EffectRow(e1), GenericArg::RowTail(t2)) => {
                let et = match t2 {
                    RowTail::Closed => EffectTail::Closed,
                    RowTail::Param(p) => EffectTail::Param(p),
                    RowTail::Infer(_) | RowTail::Error => EffectTail::Error,
                };
                if et == EffectTail::Error && matches!(t2, RowTail::Infer(_)) {
                    diagnostics.push(
                        Diagnostic::error(ErrorCode::E0300, "generic argument kind mismatch")
                            .with_primary_label(span, "incompatible generic arguments"),
                    );
                } else {
                    let e2 = EffectRow::new(None, None, et);
                    self.unify_generic_effect_rows(tys, ctx, &e1, &e2, span, diagnostics);
                }
            }
            (GenericArg::RowTail(t1), GenericArg::RowTail(t2)) => {
                let k1 = match t1 {
                    RowTail::Infer(rv) => Some(self.vars.row_var_kind(rv)),
                    _ => None,
                };
                let k2 = match t2 {
                    RowTail::Infer(rv) => Some(self.vars.row_var_kind(rv)),
                    _ => None,
                };
                match (k1, k2) {
                    (Some(RowKind::Record), Some(RowKind::Variant))
                    | (Some(RowKind::Variant), Some(RowKind::Record)) => {
                        diagnostics.push(
                            Diagnostic::error(ErrorCode::E0300, "generic argument kind mismatch")
                                .with_primary_label(span, "incompatible row kinds"),
                        );
                    }
                    (Some(RowKind::Variant), _) | (_, Some(RowKind::Variant)) => {
                        self.unify_variant_rows(
                            tys,
                            ctx,
                            &VariantRow::open(fx_index_map(), t1),
                            &VariantRow::open(fx_index_map(), t2),
                            span,
                            diagnostics,
                        );
                    }
                    _ => {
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
            }
            (GenericArg::RowTail(t1), GenericArg::RecordRow(r2)) => {
                if matches!(t1, RowTail::Infer(rv) if self.vars.row_var_kind(rv) != RowKind::Record)
                {
                    diagnostics.push(
                        Diagnostic::error(ErrorCode::E0300, "generic argument kind mismatch")
                            .with_primary_label(span, "expected record row"),
                    );
                } else {
                    self.unify_record_rows(
                        tys,
                        ctx,
                        &RecordRow::open(fx_index_map(), t1),
                        &r2,
                        span,
                        diagnostics,
                    );
                }
            }
            (GenericArg::RecordRow(r1), GenericArg::RowTail(t2)) => {
                if matches!(t2, RowTail::Infer(rv) if self.vars.row_var_kind(rv) != RowKind::Record)
                {
                    diagnostics.push(
                        Diagnostic::error(ErrorCode::E0300, "generic argument kind mismatch")
                            .with_primary_label(span, "expected record row"),
                    );
                } else {
                    self.unify_record_rows(
                        tys,
                        ctx,
                        &r1,
                        &RecordRow::open(fx_index_map(), t2),
                        span,
                        diagnostics,
                    );
                }
            }
            (GenericArg::RowTail(t1), GenericArg::VariantRow(v2)) => {
                if matches!(t1, RowTail::Infer(rv) if self.vars.row_var_kind(rv) != RowKind::Variant)
                {
                    diagnostics.push(
                        Diagnostic::error(ErrorCode::E0300, "generic argument kind mismatch")
                            .with_primary_label(span, "expected variant row"),
                    );
                } else {
                    self.unify_variant_rows(
                        tys,
                        ctx,
                        &VariantRow::open(fx_index_map(), t1),
                        &v2,
                        span,
                        diagnostics,
                    );
                }
            }
            (GenericArg::VariantRow(v1), GenericArg::RowTail(t2)) => {
                if matches!(t2, RowTail::Infer(rv) if self.vars.row_var_kind(rv) != RowKind::Variant)
                {
                    diagnostics.push(
                        Diagnostic::error(ErrorCode::E0300, "generic argument kind mismatch")
                            .with_primary_label(span, "expected variant row"),
                    );
                } else {
                    self.unify_variant_rows(
                        tys,
                        ctx,
                        &v1,
                        &VariantRow::open(fx_index_map(), t2),
                        span,
                        diagnostics,
                    );
                }
            }
            _ => {
                diagnostics.push(
                    Diagnostic::error(ErrorCode::E0300, "generic argument kind mismatch")
                        .with_primary_label(span, "incompatible generic arguments"),
                );
            }
        }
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
    use crate::tir::{
        TirBuilder, TirExpr, TirExprKind, TirMutVisitor, TirVisitor, walk_expr, walk_expr_mut,
    };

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

            let mut u1 = UnifyTable::new();
            let mut d1 = Vec::new();
            u1.unify(&mut tys, ctx, t_fwd, t_fwd, dummy_span(), &mut d1);
            prop_assert!(d1.is_empty());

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

        // Merging closed `Throw<[#Dup(Int)]>` into open `cur.tail = RowTail::Infer(rv)` must
        // add `#Dup` to `rv`'s lacks set so binding `rv` to `[#Dup(String)]` emits E0311.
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

        // `CanonTy::Fn` must distinguish Pure vs pinned WithCtx pure functions.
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

        // Unifying `..?ev` with `Throw<[#Dup]>, ..?ev` must preserve `#Dup`.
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

    #[test]
    fn eff_var_flags_follow_link_chains_and_snapshot_rolls_back() {
        let mut tys = TyInterner::new();
        let mut u = UnifyTable::new();

        // Chained pinned & no_throw propagation across linked effect variables.
        let ev1 = u.fresh_eff_var_pinned_with_ctx();
        let ev2 = u.fresh_eff_var();
        let ev3 = u.fresh_eff_var();
        u.link_eff_var(ev2, EffectRow::new(None, None, EffectTail::Infer(ev3)));
        u.link_eff_var(ev1, EffectRow::new(None, None, EffectTail::Infer(ev2)));
        assert!(u.is_eff_var_pinned_with_ctx(ev1));
        assert!(u.is_eff_var_pinned_with_ctx(ev2));
        assert!(u.is_eff_var_pinned_with_ctx(ev3));

        let nt1 = u.fresh_eff_var_no_throw(false);
        let nt2 = u.fresh_eff_var();
        let nt3 = u.fresh_eff_var();
        u.link_eff_var(nt2, EffectRow::new(None, None, EffectTail::Infer(nt3)));
        u.link_eff_var(nt1, EffectRow::new(None, None, EffectTail::Infer(nt2)));
        assert!(u.is_eff_var_no_throw(nt1));
        assert!(u.is_eff_var_no_throw(nt2));
        assert!(u.is_eff_var_no_throw(nt3));

        // Snapshot & rollback restores type variable bindings cleanly.
        let v = u.fresh_var(&mut tys);
        let snap = u.snapshot();
        let interner = Interner::new();
        let empty_scopes = fx_index_set();
        let empty_lacks = fx_index_map();
        let ctx = UnifyCtx {
            interner: &interner,
            transparent_scopes: &empty_scopes,
            param_lacks: &empty_lacks,
        };
        let int_ty = tys.int;
        let mut diags = Vec::new();
        u.unify(&mut tys, ctx, v, int_ty, dummy_span(), &mut diags);
        assert!(diags.is_empty());
        assert_eq!(u.resolve(&tys, v), int_ty);

        u.rollback(snap);
        assert_eq!(u.resolve(&tys, v), v);
    }

    #[test]
    fn canon_has_depth_cap_and_tir_visitors_traverse_nested_nodes() {
        let mut tys = TyInterner::new();
        let nested = tys.alloc(TyKind::Array(tys.int));
        let outer = tys.alloc(TyKind::Array(nested));
        assert!(tys.canonical_key(outer, 2).has_depth_cap());
        assert!(!tys.canonical_key(outer, 4).has_depth_cap());

        let b = TirBuilder::new(dummy_span());
        let mut expr = b.array(nested, vec![b.int_lit(tys.int, 1), b.int_lit(tys.int, 2)]);

        struct LitCounter(usize);
        impl TirVisitor for LitCounter {
            fn visit_expr(&mut self, expr: &TirExpr) {
                if matches!(expr.kind, TirExprKind::Literal(_)) {
                    self.0 += 1;
                }
                walk_expr(self, expr);
            }
        }
        let mut counter = LitCounter(0);
        counter.visit_expr(&expr);
        assert_eq!(counter.0, 2);

        struct RetypeInts(TyId);
        impl TirMutVisitor for RetypeInts {
            fn visit_expr_mut(&mut self, expr: &mut TirExpr) {
                if matches!(expr.kind, TirExprKind::Literal(_)) {
                    expr.ty = self.0;
                }
                walk_expr_mut(self, expr);
            }
        }
        let mut retype = RetypeInts(tys.float);
        retype.visit_expr_mut(&mut expr);
        if let TirExprKind::Array(elems) = &expr.kind {
            assert!(elems.iter().all(|e| e.ty == tys.float));
        } else {
            panic!("expected TirExprKind::Array");
        }
    }

    #[test]
    fn merge_effect_rows_preserves_effects_revealed_during_overlap_unification() {
        let mut interner = Interner::new();
        let mut tys = TyInterner::new();
        let empty_scopes = fx_index_set();
        let empty_lacks = fx_index_map();
        let f_sym = interner.intern("f");
        let boom_sym = interner.intern("Boom");
        let ctx = UnifyCtx {
            interner: &interner,
            transparent_scopes: &empty_scopes,
            param_lacks: &empty_lacks,
        };

        let mut u = UnifyTable::new();
        let ev1 = u.fresh_eff_var();
        let ev2 = u.fresh_eff_var();
        let mut boom_cases = fx_index_map();
        boom_cases.insert(boom_sym, None);
        let boom_throw = VariantRow::closed(boom_cases);

        let fn_ev1 = tys.alloc(TyKind::Fn {
            is_async: false,
            params: vec![],
            ret: tys.int,
            effects: EffectRow::new(None, None, EffectTail::Infer(ev1)),
        });
        let fn_boom = tys.alloc(TyKind::Fn {
            is_async: false,
            params: vec![],
            ret: tys.int,
            effects: EffectRow::new(None, Some(boom_throw.clone()), EffectTail::Closed),
        });

        let mut base_ask = fx_index_map();
        base_ask.insert(f_sym, fn_ev1);
        let mut extra_ask = fx_index_map();
        extra_ask.insert(f_sym, fn_boom);

        let base = EffectRow::new(
            Some(RecordRow::closed(base_ask.clone())),
            None,
            EffectTail::Infer(ev1),
        );
        let extra = EffectRow::new(
            Some(RecordRow::closed(extra_ask.clone())),
            None,
            EffectTail::Infer(ev2),
        );

        let mut diags = Vec::new();
        let merged = u.merge_effect_rows(&mut tys, ctx, &base, &extra, dummy_span(), &mut diags);
        assert!(diags.is_empty(), "unexpected diagnostics: {diags:?}");
        assert!(
            merged
                .throw
                .as_ref()
                .is_some_and(|v| v.cases.contains_key(&boom_sym)),
            "expected Throw<[#Boom]> linked via Ask overlap to be preserved: {merged:?}"
        );

        // Also verify merging against a rigid polymorphic effect parameter `..E` does not emit
        // spurious E0401 when `base`'s infer tail resolves to Closed during Ask unification.
        let mut u2 = UnifyTable::new();
        let ev_a = u2.fresh_eff_var();
        let fn_eva = tys.alloc(TyKind::Fn {
            is_async: false,
            params: vec![],
            ret: tys.int,
            effects: EffectRow::new(None, None, EffectTail::Infer(ev_a)),
        });
        let mut base_ask2 = fx_index_map();
        base_ask2.insert(f_sym, fn_eva);
        let param_e = TypeParamId(0);
        let base2 = EffectRow::new(
            Some(RecordRow::closed(base_ask2)),
            None,
            EffectTail::Infer(ev_a),
        );
        let extra2 = EffectRow::new(
            Some(RecordRow::closed(extra_ask)),
            None,
            EffectTail::Param(param_e),
        );
        let mut diags2 = Vec::new();
        let merged2 =
            u2.merge_effect_rows(&mut tys, ctx, &base2, &extra2, dummy_span(), &mut diags2);
        assert!(diags2.is_empty(), "unexpected diagnostics: {diags2:?}");
        assert_eq!(merged2.tail, EffectTail::Param(param_e));
        assert!(
            merged2
                .throw
                .as_ref()
                .is_some_and(|v| v.cases.contains_key(&boom_sym)),
            "expected Throw<[#Boom]> to be preserved alongside Param(E): {merged2:?}"
        );
    }

    #[test]
    #[should_panic(expected = "attempted to link non-Variant")]
    fn var_store_rejects_cross_kind_row_var_linking() {
        let mut u = UnifyTable::new();
        let rv = u.fresh_row_var(RowKind::Record, fx_index_set());
        u.vars
            .link_variant_row_var(rv, VariantRow::closed(fx_index_map()));
    }
}
