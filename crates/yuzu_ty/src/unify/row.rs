//! Generic Rémy row unification, effect sub-row compatibility, and row merging shared across
//! record rows, variant rows, `Ask<R>`, and `Throw<V>`.

use yuzu_base::{FxIndexMap, Interner, Span, Symbol, fx_index_map, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_resolve::TypeParamId;

use crate::ty::{RecordRow, RowKind, RowTail, RowVarId, TyId, TyInterner, VariantRow};
use crate::unify::{RowLacksConflict, UnifyCtx, UnifyTable};

/// Bundled mutable state for row-element unification callbacks.
pub(super) struct RowUnifyCx<'a, 'b> {
    table: &'a mut UnifyTable,
    tys: &'a mut TyInterner,
    ctx: UnifyCtx<'b>,
    span: Span,
    diagnostics: &'a mut Vec<Diagnostic>,
}

/// Unifies the structural operations shared by [`RecordRow`] and [`VariantRow`] across
/// symmetric Rémy row unification, effect row merging, and `Ask`/`Throw` sub-row checks.
pub(super) trait RowSpec: Sized {
    type Row: Clone;
    type Elem: Copy;

    const KIND: RowKind;
    const NOUN: &'static str;
    const ROW_NAME: &'static str;
    const EFFECT_NAME: &'static str;
    const EFFECT_CODE: ErrorCode;
    /// `Ask<{}>` still carries `WithCtx` ABI and must not collapse to `None`.
    const PRESERVE_EMPTY_EFFECT_ROW: bool;

    fn entries(row: &Self::Row) -> &FxIndexMap<Symbol, Self::Elem>;
    fn entries_mut(row: &mut Self::Row) -> &mut FxIndexMap<Symbol, Self::Elem>;
    fn tail(row: &Self::Row) -> RowTail;
    fn set_tail(row: &mut Self::Row, tail: RowTail);
    fn from_parts(entries: FxIndexMap<Symbol, Self::Elem>, tail: RowTail) -> Self::Row;

    fn normalize(table: &UnifyTable, row: &Self::Row) -> Self::Row;
    fn link_var(table: &mut UnifyTable, var: RowVarId, row: Self::Row);
    fn close_var(table: &mut UnifyTable, var: RowVarId);
    fn elem_occurs_row(
        table: &UnifyTable,
        tys: &TyInterner,
        needle: RowVarId,
        elem: Self::Elem,
    ) -> bool;

    fn unify_elem(cx: &mut RowUnifyCx<'_, '_>, label: Symbol, e1: Self::Elem, e2: Self::Elem);

    fn unify_merge_elem(
        cx: &mut RowUnifyCx<'_, '_>,
        label: Symbol,
        prev: Self::Elem,
        next: Self::Elem,
    );

    fn unify_effect_elem(
        cx: &mut RowUnifyCx<'_, '_>,
        label: Symbol,
        exp: Self::Elem,
        act: Self::Elem,
    );

    fn emit_row_mismatch(
        interner: &Interner,
        only1: &FxIndexMap<Symbol, Self::Elem>,
        only2: &FxIndexMap<Symbol, Self::Elem>,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    );

    fn emit_undeclared_effect_label(
        interner: &Interner,
        label: Symbol,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    );

    fn emit_incompatible_open_effect(span: Span, diagnostics: &mut Vec<Diagnostic>);

    fn emit_unexpected_none_effect(
        interner: &Interner,
        act: &Self::Row,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    );
}

pub(super) struct RecordRowSpec;

impl RowSpec for RecordRowSpec {
    type Row = RecordRow;
    type Elem = TyId;

    const KIND: RowKind = RowKind::Record;
    const NOUN: &'static str = "field";
    const ROW_NAME: &'static str = "record";
    const EFFECT_NAME: &'static str = "Ask";
    const EFFECT_CODE: ErrorCode = ErrorCode::E0401;
    const PRESERVE_EMPTY_EFFECT_ROW: bool = true;

    fn entries(row: &RecordRow) -> &FxIndexMap<Symbol, TyId> {
        &row.fields
    }

    fn entries_mut(row: &mut RecordRow) -> &mut FxIndexMap<Symbol, TyId> {
        &mut row.fields
    }

    fn tail(row: &RecordRow) -> RowTail {
        row.tail
    }

    fn set_tail(row: &mut RecordRow, tail: RowTail) {
        row.tail = tail;
    }

    fn from_parts(fields: FxIndexMap<Symbol, TyId>, tail: RowTail) -> RecordRow {
        RecordRow { fields, tail }
    }

    fn normalize(table: &UnifyTable, row: &RecordRow) -> RecordRow {
        table.normalize_record_row(row)
    }

    fn link_var(table: &mut UnifyTable, var: RowVarId, row: RecordRow) {
        table.vars.link_record_row_var(var, row);
    }

    fn close_var(table: &mut UnifyTable, var: RowVarId) {
        table.vars.close_record_row_var(var);
    }

    fn elem_occurs_row(table: &UnifyTable, tys: &TyInterner, needle: RowVarId, elem: TyId) -> bool {
        table.occurs_row(tys, needle, elem)
    }

    fn unify_elem(cx: &mut RowUnifyCx<'_, '_>, _label: Symbol, e1: TyId, e2: TyId) {
        cx.table
            .unify(cx.tys, cx.ctx, e1, e2, cx.span, cx.diagnostics);
    }

    fn unify_merge_elem(cx: &mut RowUnifyCx<'_, '_>, _label: Symbol, prev: TyId, next: TyId) {
        cx.table
            .with_container_depth(|t| t.unify(cx.tys, cx.ctx, prev, next, cx.span, cx.diagnostics));
    }

    fn unify_effect_elem(cx: &mut RowUnifyCx<'_, '_>, _label: Symbol, exp: TyId, act: TyId) {
        // `Ask` fields are contravariant inputs stored inside `$ctx` (no ABI adapter).
        cx.table
            .with_container_depth(|t| t.unify(cx.tys, cx.ctx, act, exp, cx.span, cx.diagnostics));
    }

    fn emit_row_mismatch(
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

    fn emit_undeclared_effect_label(
        interner: &Interner,
        label: Symbol,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0401,
                format!(
                    "function requires undeclared `Ask` field `{}`",
                    interner.resolve(label)
                ),
            )
            .with_primary_label(span, "incompatible `Ask` effect"),
        );
    }

    fn emit_incompatible_open_effect(span: Span, diagnostics: &mut Vec<Diagnostic>) {
        diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0401,
                "function requires open `Ask` row not allowed by expected signature",
            )
            .with_primary_label(span, "incompatible open `Ask` row"),
        );
    }

    fn emit_unexpected_none_effect(
        interner: &Interner,
        act: &RecordRow,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        for &k in act.fields.keys() {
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
        if act.fields.is_empty() && matches!(act.tail, RowTail::Closed | RowTail::Infer(_)) {
            diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0401,
                    "function requires `Ask<{}>` context, but expected pure function",
                )
                .with_primary_label(span, "unexpected `Ask<{}>` effect"),
            );
        }
        if matches!(act.tail, RowTail::Param(_)) {
            diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0401,
                    "function requires polymorphic `Ask` row where pure function is expected",
                )
                .with_primary_label(span, "unexpected open `Ask` effect"),
            );
        }
    }
}

pub(super) struct VariantRowSpec;

impl RowSpec for VariantRowSpec {
    type Row = VariantRow;
    type Elem = Option<TyId>;

    const KIND: RowKind = RowKind::Variant;
    const NOUN: &'static str = "variant tag";
    const ROW_NAME: &'static str = "variant";
    const EFFECT_NAME: &'static str = "Throw";
    const EFFECT_CODE: ErrorCode = ErrorCode::E0402;
    const PRESERVE_EMPTY_EFFECT_ROW: bool = false;

    fn entries(row: &VariantRow) -> &FxIndexMap<Symbol, Option<TyId>> {
        &row.cases
    }

    fn entries_mut(row: &mut VariantRow) -> &mut FxIndexMap<Symbol, Option<TyId>> {
        &mut row.cases
    }

    fn tail(row: &VariantRow) -> RowTail {
        row.tail
    }

    fn set_tail(row: &mut VariantRow, tail: RowTail) {
        row.tail = tail;
    }

    fn from_parts(cases: FxIndexMap<Symbol, Option<TyId>>, tail: RowTail) -> VariantRow {
        VariantRow { cases, tail }
    }

    fn normalize(table: &UnifyTable, row: &VariantRow) -> VariantRow {
        table.normalize_variant_row(row)
    }

    fn link_var(table: &mut UnifyTable, var: RowVarId, row: VariantRow) {
        table.vars.link_variant_row_var(var, row);
    }

    fn close_var(table: &mut UnifyTable, var: RowVarId) {
        table.vars.close_variant_row_var(var);
    }

    fn elem_occurs_row(
        table: &UnifyTable,
        tys: &TyInterner,
        needle: RowVarId,
        elem: Option<TyId>,
    ) -> bool {
        elem.is_some_and(|t| table.occurs_row(tys, needle, t))
    }

    fn unify_elem(cx: &mut RowUnifyCx<'_, '_>, label: Symbol, e1: Option<TyId>, e2: Option<TyId>) {
        match (e1, e2) {
            (Some(t1), Some(t2)) => {
                cx.table
                    .unify(cx.tys, cx.ctx, t1, t2, cx.span, cx.diagnostics);
            }
            (None, None) => {}
            _ => {
                cx.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0312,
                        format!(
                            "variant tag `#{}` payload mismatch (0-arg tag vs payload tag)",
                            cx.ctx.interner.resolve(label)
                        ),
                    )
                    .with_primary_label(cx.span, "payload presence differs"),
                );
            }
        }
    }

    fn unify_merge_elem(
        cx: &mut RowUnifyCx<'_, '_>,
        label: Symbol,
        prev: Option<TyId>,
        next: Option<TyId>,
    ) {
        match (prev, next) {
            (Some(t1), Some(t2)) => {
                cx.table.with_container_depth(|t| {
                    t.unify(cx.tys, cx.ctx, t1, t2, cx.span, cx.diagnostics);
                });
            }
            (None, None) => {}
            _ => {
                cx.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0312,
                        format!(
                            "variant tag `#{}` payload mismatch when merging `Throw` effects",
                            cx.ctx.interner.resolve(label)
                        ),
                    )
                    .with_primary_label(cx.span, "payload mismatch"),
                );
            }
        }
    }

    fn unify_effect_elem(
        cx: &mut RowUnifyCx<'_, '_>,
        label: Symbol,
        exp: Option<TyId>,
        act: Option<TyId>,
    ) {
        match (exp, act) {
            (Some(t1), Some(t2)) => {
                cx.table.with_container_depth(|t| {
                    t.unify(cx.tys, cx.ctx, t1, t2, cx.span, cx.diagnostics);
                });
            }
            (None, None) => {}
            _ => {
                cx.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0312,
                        format!(
                            "thrown variant `#{}` payload mismatch",
                            cx.ctx.interner.resolve(label)
                        ),
                    )
                    .with_primary_label(cx.span, "payload mismatch"),
                );
            }
        }
    }

    fn emit_row_mismatch(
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

    fn emit_undeclared_effect_label(
        interner: &Interner,
        label: Symbol,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0402,
                format!(
                    "function throws undeclared variant `#{}`",
                    interner.resolve(label)
                ),
            )
            .with_primary_label(span, "incompatible `Throw` effect"),
        );
    }

    fn emit_incompatible_open_effect(span: Span, diagnostics: &mut Vec<Diagnostic>) {
        diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0402,
                "function throws open variant row not allowed by expected signature",
            )
            .with_primary_label(span, "incompatible open `Throw` row"),
        );
    }

    fn emit_unexpected_none_effect(
        interner: &Interner,
        act: &VariantRow,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        for &tag in act.cases.keys() {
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
        if matches!(act.tail, RowTail::Param(_)) {
            diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0402,
                    "function throws polymorphic variant row where no `Throw` effect is allowed",
                )
                .with_primary_label(span, "unexpected open `Throw` effect"),
            );
        }
    }
}

impl UnifyTable {
    /// Rémy record row unification with Lacks constraints.
    pub fn unify_record_rows(
        &mut self,
        tys: &mut TyInterner,
        ctx: UnifyCtx<'_>,
        raw_r1: &RecordRow,
        raw_r2: &RecordRow,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        self.unify_rows_generic::<RecordRowSpec>(tys, ctx, raw_r1, raw_r2, span, diagnostics);
    }

    /// Rémy variant row unification with Lacks constraints.
    pub fn unify_variant_rows(
        &mut self,
        tys: &mut TyInterner,
        ctx: UnifyCtx<'_>,
        raw_v1: &VariantRow,
        raw_v2: &VariantRow,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        self.unify_rows_generic::<VariantRowSpec>(tys, ctx, raw_v1, raw_v2, span, diagnostics);
    }

    pub(super) fn unify_rows_generic<S: RowSpec>(
        &mut self,
        tys: &mut TyInterner,
        ctx: UnifyCtx<'_>,
        raw1: &S::Row,
        raw2: &S::Row,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let interner = ctx.interner;
        let r1 = S::normalize(self, raw1);
        let r2 = S::normalize(self, raw2);

        let mut only1 = fx_index_map();
        let mut only2 = fx_index_map();
        let mut common = Vec::new();

        for (&k, &v1) in S::entries(&r1) {
            if let Some(&v2) = S::entries(&r2).get(&k) {
                common.push((k, v1, v2));
            } else {
                only1.insert(k, v1);
            }
        }
        for (&k, &v2) in S::entries(&r2) {
            if !S::entries(&r1).contains_key(&k) {
                only2.insert(k, v2);
            }
        }

        {
            let mut cx = RowUnifyCx {
                table: self,
                tys,
                ctx,
                span,
                diagnostics,
            };
            for (k, v1, v2) in common {
                S::unify_elem(&mut cx, k, v1, v2);
            }
        }

        // Re-normalize remainders in case unifying common entries linked either row tail.
        let rem1 = S::normalize(self, &S::from_parts(only1, S::tail(&r1)));
        let rem2 = S::normalize(self, &S::from_parts(only2, S::tail(&r2)));
        if S::tail(&rem1) != S::tail(&r1) || S::tail(&rem2) != S::tail(&r2) {
            self.unify_rows_generic::<S>(tys, ctx, &rem1, &rem2, span, diagnostics);
            return;
        }
        let only1 = S::entries(&rem1).clone();
        let only2 = S::entries(&rem2).clone();

        match (S::tail(&rem1), S::tail(&rem2)) {
            (RowTail::Error, _) | (_, RowTail::Error) => {}
            (RowTail::Closed, RowTail::Closed) => {
                if !only1.is_empty() || !only2.is_empty() {
                    S::emit_row_mismatch(interner, &only1, &only2, span, diagnostics);
                }
            }
            (RowTail::Param(p1), RowTail::Param(p2)) => {
                if p1 != p2 || !only1.is_empty() || !only2.is_empty() {
                    S::emit_row_mismatch(interner, &only1, &only2, span, diagnostics);
                }
            }
            (RowTail::Param(_), RowTail::Closed) | (RowTail::Closed, RowTail::Param(_)) => {
                S::emit_row_mismatch(interner, &only1, &only2, span, diagnostics);
            }
            (RowTail::Infer(v), other_tail @ (RowTail::Closed | RowTail::Param(_))) => {
                let mut cx = RowUnifyCx {
                    table: self,
                    tys,
                    ctx,
                    span,
                    diagnostics,
                };
                bind_row_var_to_tail::<S>(&mut cx, v, other_tail, &only1, only2, true);
            }
            (other_tail @ (RowTail::Closed | RowTail::Param(_)), RowTail::Infer(v)) => {
                let mut cx = RowUnifyCx {
                    table: self,
                    tys,
                    ctx,
                    span,
                    diagnostics,
                };
                bind_row_var_to_tail::<S>(&mut cx, v, other_tail, &only2, only1, false);
            }
            (RowTail::Infer(v1), RowTail::Infer(v2)) => {
                if v1 == v2 {
                    if !only1.is_empty() || !only2.is_empty() {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0302,
                                format!(
                                    "infinite {} row detected (self-referential row variable)",
                                    S::ROW_NAME
                                ),
                            )
                            .with_primary_label(span, format!("cyclic {} row", S::ROW_NAME)),
                        );
                    }
                    return;
                }
                let ok1 = self.check_lacks(
                    v1,
                    only2.keys().copied(),
                    interner,
                    S::NOUN,
                    span,
                    diagnostics,
                );
                let ok2 = self.check_lacks(
                    v2,
                    only1.keys().copied(),
                    interner,
                    S::NOUN,
                    span,
                    diagnostics,
                );
                if !ok1 || !ok2 {
                    return;
                }
                let v1_in_only2 = only2
                    .values()
                    .any(|&e| S::elem_occurs_row(self, tys, v1, e));
                let v2_in_only1 = only1
                    .values()
                    .any(|&e| S::elem_occurs_row(self, tys, v2, e));
                let mutual_cycle = only1
                    .values()
                    .any(|&e| S::elem_occurs_row(self, tys, v1, e))
                    && only2
                        .values()
                        .any(|&e| S::elem_occurs_row(self, tys, v2, e));
                if v1_in_only2 || v2_in_only1 || mutual_cycle {
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0302,
                            format!("infinite {} row detected (occurs check)", S::ROW_NAME),
                        )
                        .with_primary_label(span, format!("cyclic {} row", S::ROW_NAME)),
                    );
                    return;
                }
                let mut merged_lacks = self.row_lacks(v1);
                merged_lacks.extend(self.row_lacks(v2));
                merged_lacks.extend(only1.keys().copied());
                merged_lacks.extend(only2.keys().copied());
                let v3 = self.fresh_row_var(S::KIND, merged_lacks);
                S::link_var(self, v1, S::from_parts(only2, RowTail::Infer(v3)));
                S::link_var(self, v2, S::from_parts(only1, RowTail::Infer(v3)));
            }
        }
    }

    /// Merge `next` into `target` (used when flattening/combining `Ask` or `Throw` effect rows),
    /// unifying overlapping entries to fixpoint, combining open tails, and enforcing Lacks.
    pub(super) fn merge_row_into_generic<S: RowSpec>(
        &mut self,
        tys: &mut TyInterner,
        ctx: UnifyCtx<'_>,
        target: &mut Option<S::Row>,
        next: &S::Row,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let mut flat_next = S::normalize(self, next);
        let Some(cur) = target.as_mut() else {
            *target = Some(flat_next);
            return;
        };

        let mut unified_keys = fx_index_set();
        loop {
            let mut common = Vec::new();
            for (&k, &v) in S::entries(&flat_next) {
                if let Some(&prev) = S::entries(cur).get(&k)
                    && unified_keys.insert(k)
                {
                    common.push((k, prev, v));
                }
            }
            {
                let mut cx = RowUnifyCx {
                    table: self,
                    tys,
                    ctx,
                    span,
                    diagnostics,
                };
                for (k, prev, v) in common {
                    S::unify_merge_elem(&mut cx, k, prev, v);
                }
            }
            let next_cur = S::normalize(self, cur);
            let next_flat = S::normalize(self, &flat_next);
            let changed = S::tail(&next_cur) != S::tail(cur)
                || S::tail(&next_flat) != S::tail(&flat_next)
                || S::entries(&next_cur).len() != S::entries(cur).len()
                || S::entries(&next_flat).len() != S::entries(&flat_next).len();
            *cur = next_cur;
            flat_next = next_flat;
            if !changed {
                break;
            }
        }

        for (&k, &v) in S::entries(&flat_next) {
            S::entries_mut(cur).entry(k).or_insert(v);
        }

        let cur_tail = S::tail(cur);
        let next_tail = S::tail(&flat_next);
        if cur_tail == RowTail::Closed {
            S::set_tail(cur, next_tail);
        } else if next_tail != RowTail::Closed && next_tail != cur_tail {
            if matches!(cur_tail, RowTail::Infer(_)) || matches!(next_tail, RowTail::Infer(_)) {
                let r1 = S::from_parts(fx_index_map(), cur_tail);
                let r2 = S::from_parts(fx_index_map(), next_tail);
                self.with_container_depth(|t| {
                    t.unify_rows_generic::<S>(tys, ctx, &r1, &r2, span, diagnostics);
                });
                *cur = S::normalize(self, cur);
            } else {
                diagnostics.push(
                    Diagnostic::error(
                        S::EFFECT_CODE,
                        format!(
                            "cannot combine multiple distinct polymorphic `{}` row tails",
                            S::EFFECT_NAME
                        ),
                    )
                    .with_primary_label(
                        span,
                        format!("conflicting polymorphic `{}` row tails", S::EFFECT_NAME),
                    ),
                );
            }
        }

        let labels: Vec<Symbol> = S::entries(cur).keys().copied().collect();
        match S::tail(cur) {
            RowTail::Infer(rv) => {
                self.enforce_row_lacks_all(rv, labels, ctx, S::NOUN, span, diagnostics);
            }
            RowTail::Param(tp) => {
                for label in labels {
                    if !ctx.param_lacks.get(&tp).is_some_and(|s| s.contains(&label)) {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "row parameter is not guaranteed to lack {} `{}`",
                                    S::NOUN,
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

    /// Check/unify an `Ask` or `Throw` sub-row (`act_sub ⊆ exp_sub`), returning any overflow
    /// entries/tail that must be absorbed into `exp.tail`.
    pub(super) fn unify_effect_subrow_generic<S: RowSpec>(
        &mut self,
        tys: &mut TyInterner,
        ctx: UnifyCtx<'_>,
        subrows: (Option<&S::Row>, Option<&S::Row>),
        exp_tail_allows: bool,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<S::Row> {
        let interner = ctx.interner;
        match subrows {
            (_, None) => None,
            (Some(er), Some(ar)) => {
                let mut er_flat = S::normalize(self, er);
                let mut ar_flat = S::normalize(self, ar);
                let mut unified_keys = fx_index_set();
                loop {
                    let mut common = Vec::new();
                    for (&k, &act_e) in S::entries(&ar_flat) {
                        if let Some(&exp_e) = S::entries(&er_flat).get(&k)
                            && unified_keys.insert(k)
                        {
                            common.push((k, exp_e, act_e));
                        }
                    }
                    {
                        let mut cx = RowUnifyCx {
                            table: self,
                            tys,
                            ctx,
                            span,
                            diagnostics,
                        };
                        for (k, exp_e, act_e) in common {
                            S::unify_effect_elem(&mut cx, k, exp_e, act_e);
                        }
                    }
                    let next_er = S::normalize(self, &er_flat);
                    let next_ar = S::normalize(self, &ar_flat);
                    let changed = S::tail(&next_er) != S::tail(&er_flat)
                        || S::tail(&next_ar) != S::tail(&ar_flat)
                        || S::entries(&next_er).len() != S::entries(&er_flat).len()
                        || S::entries(&next_ar).len() != S::entries(&ar_flat).len();
                    er_flat = next_er;
                    ar_flat = next_ar;
                    if !changed {
                        break;
                    }
                }

                let mut missing = fx_index_map();
                let mut extra_entries = fx_index_map();
                let mut extra_tail = RowTail::Closed;

                for (&k, &act_e) in S::entries(&ar_flat) {
                    if S::entries(&er_flat).contains_key(&k) {
                        continue;
                    }
                    if matches!(S::tail(&er_flat), RowTail::Infer(_)) {
                        missing.insert(k, act_e);
                    } else if exp_tail_allows {
                        extra_entries.insert(k, act_e);
                    } else {
                        S::emit_undeclared_effect_label(interner, k, span, diagnostics);
                    }
                }

                match S::tail(&er_flat) {
                    RowTail::Infer(er_rv) => {
                        let ok_lacks = self.check_lacks(
                            er_rv,
                            missing.keys().copied(),
                            interner,
                            S::NOUN,
                            span,
                            diagnostics,
                        );
                        let occurs = missing
                            .values()
                            .any(|&e| S::elem_occurs_row(self, tys, er_rv, e));
                        if occurs {
                            diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0302,
                                    format!(
                                        "infinite `{}` {} row detected (occurs check)",
                                        S::EFFECT_NAME,
                                        S::ROW_NAME
                                    ),
                                )
                                .with_primary_label(
                                    span,
                                    format!("cyclic `{}` row", S::EFFECT_NAME),
                                ),
                            );
                        } else if ok_lacks {
                            match S::tail(&ar_flat) {
                                RowTail::Closed | RowTail::Error => {
                                    if !missing.is_empty() {
                                        let mut next_lacks = self.row_lacks(er_rv);
                                        next_lacks.extend(missing.keys().copied());
                                        let next_rv = self.fresh_row_var(S::KIND, next_lacks);
                                        S::link_var(
                                            self,
                                            er_rv,
                                            S::from_parts(missing, RowTail::Infer(next_rv)),
                                        );
                                    }
                                }
                                RowTail::Param(p) => {
                                    if self.check_param_lacks(
                                        er_rv,
                                        p,
                                        ctx,
                                        S::NOUN,
                                        span,
                                        diagnostics,
                                    ) {
                                        S::link_var(
                                            self,
                                            er_rv,
                                            S::from_parts(missing, RowTail::Param(p)),
                                        );
                                    }
                                }
                                RowTail::Infer(ar_rv) => {
                                    if ar_rv == er_rv {
                                        if !missing.is_empty() {
                                            diagnostics.push(
                                                Diagnostic::error(
                                                    ErrorCode::E0302,
                                                    format!(
                                                        "infinite `{}` {} row detected (occurs check)",
                                                        S::EFFECT_NAME,
                                                        S::ROW_NAME
                                                    ),
                                                )
                                                .with_primary_label(
                                                    span,
                                                    format!("cyclic `{}` row", S::EFFECT_NAME),
                                                ),
                                            );
                                        }
                                    } else {
                                        let mut merged_lacks = self.row_lacks(er_rv);
                                        merged_lacks.extend(self.row_lacks(ar_rv));
                                        merged_lacks.extend(missing.keys().copied());
                                        let shared_rv = self.fresh_row_var(S::KIND, merged_lacks);
                                        S::link_var(
                                            self,
                                            er_rv,
                                            S::from_parts(missing, RowTail::Infer(shared_rv)),
                                        );
                                        S::link_var(
                                            self,
                                            ar_rv,
                                            S::from_parts(
                                                fx_index_map(),
                                                RowTail::Infer(shared_rv),
                                            ),
                                        );
                                    }
                                }
                            }
                        }
                    }
                    er_tail => match S::tail(&ar_flat) {
                        RowTail::Closed | RowTail::Error => {}
                        RowTail::Param(p) => {
                            if er_tail == RowTail::Param(p) {
                                // Exact open row match.
                            } else if exp_tail_allows {
                                extra_tail = RowTail::Param(p);
                            } else {
                                S::emit_incompatible_open_effect(span, diagnostics);
                            }
                        }
                        RowTail::Infer(rv) => {
                            if exp_tail_allows {
                                extra_tail = RowTail::Infer(rv);
                            } else if let RowTail::Param(p) = er_tail {
                                if self.check_param_lacks(rv, p, ctx, S::NOUN, span, diagnostics) {
                                    S::link_var(
                                        self,
                                        rv,
                                        S::from_parts(fx_index_map(), RowTail::Param(p)),
                                    );
                                }
                            } else if er_tail == RowTail::Closed {
                                S::close_var(self, rv);
                            }
                        }
                    },
                }

                (!extra_entries.is_empty() || extra_tail != RowTail::Closed)
                    .then(|| S::from_parts(extra_entries, extra_tail))
            }
            (None, Some(ar)) => {
                let ar_flat = S::normalize(self, ar);
                if exp_tail_allows {
                    let keep = S::PRESERVE_EMPTY_EFFECT_ROW
                        || !S::entries(&ar_flat).is_empty()
                        || S::tail(&ar_flat) != RowTail::Closed;
                    keep.then_some(ar_flat)
                } else {
                    S::emit_unexpected_none_effect(interner, &ar_flat, span, diagnostics);
                    if let RowTail::Infer(rv) = S::tail(&ar_flat) {
                        S::close_var(self, rv);
                    }
                    None
                }
            }
        }
    }

    pub(super) fn enforce_row_lacks_all(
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

    pub(super) fn check_lacks(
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

    pub(super) fn check_param_lacks(
        &self,
        var: RowVarId,
        param: TypeParamId,
        ctx: UnifyCtx<'_>,
        noun: &str,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> bool {
        let required = self.row_lacks(var);
        let guaranteed = ctx.param_lacks.get(&param);
        let mut ok = true;
        for sym in required {
            if !guaranteed.is_some_and(|set| set.contains(&sym)) {
                diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0311,
                        format!(
                            "row parameter is not guaranteed to lack {noun} `{}`",
                            ctx.interner.resolve(sym)
                        ),
                    )
                    .with_primary_label(span, "missing lacks constraint on rigid row parameter"),
                );
                ok = false;
            }
        }
        ok
    }
}

fn bind_row_var_to_tail<S: RowSpec>(
    cx: &mut RowUnifyCx<'_, '_>,
    var: RowVarId,
    other_tail: RowTail,
    must_be_empty: &FxIndexMap<Symbol, S::Elem>,
    incoming: FxIndexMap<Symbol, S::Elem>,
    var_is_lhs: bool,
) {
    if !must_be_empty.is_empty() {
        if var_is_lhs {
            S::emit_row_mismatch(
                cx.ctx.interner,
                must_be_empty,
                &incoming,
                cx.span,
                cx.diagnostics,
            );
        } else {
            S::emit_row_mismatch(
                cx.ctx.interner,
                &incoming,
                must_be_empty,
                cx.span,
                cx.diagnostics,
            );
        }
        return;
    }
    if !cx.table.check_lacks(
        var,
        incoming.keys().copied(),
        cx.ctx.interner,
        S::NOUN,
        cx.span,
        cx.diagnostics,
    ) {
        return;
    }
    if let RowTail::Param(p) = other_tail
        && !cx
            .table
            .check_param_lacks(var, p, cx.ctx, S::NOUN, cx.span, cx.diagnostics)
    {
        return;
    }
    if incoming
        .values()
        .any(|&e| S::elem_occurs_row(cx.table, cx.tys, var, e))
    {
        cx.diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0302,
                format!("infinite {} row detected (occurs check)", S::ROW_NAME),
            )
            .with_primary_label(cx.span, format!("cyclic {} row", S::ROW_NAME)),
        );
        return;
    }
    S::link_var(cx.table, var, S::from_parts(incoming, other_tail));
}
