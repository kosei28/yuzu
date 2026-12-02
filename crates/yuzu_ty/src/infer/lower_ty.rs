//! Type expression lowering, effect clause lowering, row constraint collection, and generic instantiation.

use yuzu_base::{FxIndexMap, FxIndexSet, Span, Symbol, fx_index_map, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::*;
use yuzu_resolve::{DefId, DefKind, PrimTy, Res, StdBuiltinType, TypeParamId};

use crate::comptime_api::ComptimeValue;
use crate::ty::{
    EffectRow, EffectTail, GenericArg, RecordRow, RowKind, RowTail, TyId, TyKind, VariantRow,
};

use super::{Checker, RowConstraintAcc};

impl Checker<'_> {
    pub(super) fn lower_effects(&mut self, items: &[EffectItem], span: Span) -> EffectRow {
        let mut ask: Option<RecordRow> = None;
        let mut throw: Option<VariantRow> = None;
        let mut tail = EffectTail::Closed;

        for item in items {
            match item {
                EffectItem::Ask(ty_expr) => {
                    let tspan = self.hir.source_map.type_span(*ty_expr);
                    let ty = self.lower_type_expr(*ty_expr);
                    let head = self.expand_head(ty);
                    match self.state.tys.get(head).clone() {
                        TyKind::Record(row) => {
                            let flat = self.unify.normalize_record_row(&row);
                            match &mut ask {
                                Some(cur) => {
                                    for (k, v) in flat.fields {
                                        if let Some(&prev) = cur.fields.get(&k) {
                                            self.unify_in_container(prev, v, tspan);
                                        } else {
                                            cur.fields.insert(k, v);
                                        }
                                    }
                                    if cur.tail == RowTail::Closed {
                                        cur.tail = flat.tail;
                                    } else if flat.tail != RowTail::Closed && flat.tail != cur.tail
                                    {
                                        self.state.diagnostics.push(
                                            Diagnostic::error(
                                                ErrorCode::E0300,
                                                "effect clause cannot combine multiple distinct `Ask` row tails",
                                            )
                                            .with_primary_label(tspan, "conflicting `Ask` row tail"),
                                        );
                                    }
                                }
                                None => ask = Some(flat),
                            }
                        }
                        TyKind::Error => {}
                        _ => {
                            let found = self.state.tys.display(head, self.interner);
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    format!("`Ask` effect requires a record type, found `{found}`"),
                                )
                                .with_primary_label(tspan, "expected record type"),
                            );
                        }
                    }
                }
                EffectItem::Throw(ty_expr) => {
                    let tspan = self.hir.source_map.type_span(*ty_expr);
                    let ty = self.lower_type_expr(*ty_expr);
                    let head = self.expand_head(ty);
                    match self.state.tys.get(head).clone() {
                        TyKind::Never | TyKind::Error => {}
                        TyKind::Variant(row) => {
                            let flat = self.unify.normalize_variant_row(&row);
                            match &mut throw {
                                Some(cur) => {
                                    for (tag, payload) in flat.cases {
                                        if let Some(&prev) = cur.cases.get(&tag) {
                                            match (prev, payload) {
                                                (Some(t1), Some(t2)) => {
                                                    self.unify_in_container(t1, t2, tspan)
                                                }
                                                (None, None) => {}
                                                _ => {
                                                    self.state.diagnostics.push(
                                                        Diagnostic::error(
                                                            ErrorCode::E0312,
                                                            format!(
                                                                "variant tag `#{}` payload mismatch in `Throw` effect",
                                                                self.interner.resolve(tag)
                                                            ),
                                                        )
                                                        .with_primary_label(tspan, "payload mismatch"),
                                                    );
                                                }
                                            }
                                        } else {
                                            cur.cases.insert(tag, payload);
                                        }
                                    }
                                    if cur.tail == RowTail::Closed {
                                        cur.tail = flat.tail;
                                    } else if flat.tail != RowTail::Closed && flat.tail != cur.tail
                                    {
                                        self.state.diagnostics.push(
                                            Diagnostic::error(
                                                ErrorCode::E0300,
                                                "effect clause cannot combine multiple distinct `Throw` row tails",
                                            )
                                            .with_primary_label(tspan, "conflicting `Throw` row tail"),
                                        );
                                    }
                                }
                                None => throw = Some(flat),
                            }
                        }
                        _ => {
                            let found = self.state.tys.display(head, self.interner);
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    format!(
                                        "`Throw` effect requires a variant type, found `{found}`"
                                    ),
                                )
                                .with_primary_label(tspan, "expected variant type"),
                            );
                        }
                    }
                }
                EffectItem::RowVar(row_use) => {
                    if let Some(tp) = self.rf.row_uses.get(row_use).copied() {
                        if tail != EffectTail::Closed {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    "effect clause cannot have more than one effect row variable",
                                )
                                .with_primary_label(span, "duplicate effect row tail"),
                            );
                        }
                        tail = EffectTail::Param(tp);
                    } else {
                        tail = EffectTail::Error;
                    }
                }
            }
        }

        EffectRow::new(ask, throw, tail)
    }

    pub(super) fn collect_row_constraints(
        &mut self,
        ty: TyId,
        lacks: &mut FxIndexMap<TypeParamId, FxIndexSet<Symbol>>,
        kinds: &mut FxIndexMap<TypeParamId, RowKind>,
        eff_params: &mut FxIndexSet<TypeParamId>,
        container_eff_params: &mut FxIndexSet<TypeParamId>,
    ) {
        let mut acc = RowConstraintAcc {
            lacks,
            kinds,
            eff_params,
            container_eff_params,
            seen: fx_index_set(),
            visited_aliases: fx_index_set(),
        };
        self.collect_row_constraints_inner(ty, false, 0, &mut acc);
    }

    pub(super) fn collect_row_constraints_inner(
        &mut self,
        ty: TyId,
        in_container: bool,
        fn_depth: u32,
        acc: &mut RowConstraintAcc<'_>,
    ) {
        let depth_bucket = u8::try_from(fn_depth.min(2)).unwrap_or(2);
        if !acc.seen.insert((ty, in_container, depth_bucket)) {
            return;
        }
        match self.state.tys.get(ty).clone() {
            TyKind::Tuple(elems) => {
                for e in elems {
                    self.collect_row_constraints_inner(e, true, fn_depth, acc);
                }
            }
            TyKind::Array(e) => {
                self.collect_row_constraints_inner(e, true, fn_depth, acc);
            }
            TyKind::Dict(k, v) => {
                self.collect_row_constraints_inner(k, true, fn_depth, acc);
                self.collect_row_constraints_inner(v, true, fn_depth, acc);
            }
            TyKind::Task { ok, err } => {
                self.collect_row_constraints_inner(ok, true, fn_depth, acc);
                self.collect_row_constraints_inner(err, true, fn_depth, acc);
            }
            TyKind::Record(row) => {
                if let RowTail::Param(tp) = row.tail {
                    acc.kinds.insert(tp, RowKind::Record);
                    acc.lacks
                        .entry(tp)
                        .or_insert_with(fx_index_set)
                        .extend(row.fields.keys().copied());
                }
                for v in row.fields.values().copied() {
                    self.collect_row_constraints_inner(v, true, fn_depth, acc);
                }
            }
            TyKind::Variant(row) => {
                if let RowTail::Param(tp) = row.tail {
                    acc.kinds.insert(tp, RowKind::Variant);
                    acc.lacks
                        .entry(tp)
                        .or_insert_with(fx_index_set)
                        .extend(row.cases.keys().copied());
                }
                for v in row.cases.values().flatten().copied() {
                    self.collect_row_constraints_inner(v, true, fn_depth, acc);
                }
            }
            TyKind::Fn {
                is_async,
                params,
                ret,
                effects,
            } => {
                for p in params {
                    self.collect_row_constraints_inner(p, in_container, fn_depth + 1, acc);
                }
                // An `async fn`'s return value is wrapped in `Task<ret, err>` (`Promise`), so
                // any function inside `ret` resides inside a container and must keep `WithCtx`.
                self.collect_row_constraints_inner(
                    ret,
                    in_container || is_async,
                    fn_depth + 1,
                    acc,
                );
                if let Some(ask) = &effects.ask {
                    if let RowTail::Param(tp) = ask.tail {
                        acc.kinds.insert(tp, RowKind::Record);
                        acc.lacks
                            .entry(tp)
                            .or_insert_with(fx_index_set)
                            .extend(ask.fields.keys().copied());
                    }
                    for v in ask.fields.values().copied() {
                        self.collect_row_constraints_inner(v, true, fn_depth, acc);
                    }
                }
                if let Some(throw) = &effects.throw {
                    if let RowTail::Param(tp) = throw.tail {
                        acc.kinds.insert(tp, RowKind::Variant);
                        acc.lacks
                            .entry(tp)
                            .or_insert_with(fx_index_set)
                            .extend(throw.cases.keys().copied());
                    }
                    for v in throw.cases.values().flatten().copied() {
                        self.collect_row_constraints_inner(v, true, fn_depth, acc);
                    }
                }
                if let EffectTail::Param(tp) = effects.tail {
                    acc.eff_params.insert(tp);
                    if in_container || fn_depth >= 2 {
                        acc.container_eff_params.insert(tp);
                    }
                }
            }
            TyKind::Alias { def_id, args } => {
                if let Some(info) = self.state.tys.alias_defs.get(&def_id).cloned()
                    && acc.visited_aliases.insert(def_id)
                {
                    let expanded = self
                        .state
                        .tys
                        .substitute(info.target, &info.type_params, &args);
                    self.collect_row_constraints_inner(expanded, in_container, fn_depth, acc);
                    acc.visited_aliases.shift_remove(&def_id);
                } else {
                    self.collect_generic_arg_row_constraints(&args, fn_depth, acc);
                }
            }
            TyKind::Opaque { args, .. } | TyKind::Extern { args, .. } => {
                self.collect_generic_arg_row_constraints(&args, fn_depth, acc);
            }
            _ => {}
        }
    }

    pub(super) fn collect_generic_arg_row_constraints(
        &mut self,
        args: &[GenericArg],
        fn_depth: u32,
        acc: &mut RowConstraintAcc<'_>,
    ) {
        for a in args {
            match a {
                GenericArg::Type(t) => {
                    self.collect_row_constraints_inner(*t, true, fn_depth, acc);
                }
                GenericArg::RecordRow(r) => {
                    if let RowTail::Param(tp) = r.tail {
                        acc.kinds.insert(tp, RowKind::Record);
                        acc.lacks
                            .entry(tp)
                            .or_insert_with(fx_index_set)
                            .extend(r.fields.keys().copied());
                    }
                    for v in r.fields.values().copied() {
                        self.collect_row_constraints_inner(v, true, fn_depth, acc);
                    }
                }
                GenericArg::VariantRow(v) => {
                    if let RowTail::Param(tp) = v.tail {
                        acc.kinds.insert(tp, RowKind::Variant);
                        acc.lacks
                            .entry(tp)
                            .or_insert_with(fx_index_set)
                            .extend(v.cases.keys().copied());
                    }
                    for p in v.cases.values().flatten().copied() {
                        self.collect_row_constraints_inner(p, true, fn_depth, acc);
                    }
                }
                GenericArg::RowTail(_) => {}
            }
        }
    }

    pub(crate) fn check_type_arg_count(
        &mut self,
        args: &[TypeArg],
        name: &str,
        expected: usize,
        span: Span,
    ) -> bool {
        if args.len() != expected {
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0301,
                    format!(
                        "`{name}` expects {expected} type argument(s), found {}",
                        args.len()
                    ),
                )
                .with_primary_label(span, "type argument count mismatch"),
            );
            false
        } else {
            true
        }
    }

    pub(crate) fn require_type_arg(
        &mut self,
        args: &[TypeArg],
        index: usize,
        name: &str,
        expected_count: usize,
        span: Span,
    ) -> TyId {
        match args.get(index) {
            Some(TypeArg::Type(t)) => self.lower_type_expr(*t),
            _ => {
                if args.len() == expected_count {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0301,
                            format!("`{name}` expects a type argument at position {}", index + 1),
                        )
                        .with_primary_label(span, "expected type argument"),
                    );
                }
                self.state.tys.error
            }
        }
    }

    pub(super) fn lower_generic_args(
        &mut self,
        args: &[TypeArg],
        expected_params: &[TypeParamId],
        name: &str,
        span: Span,
    ) -> Vec<GenericArg> {
        self.check_type_arg_count(args, name, expected_params.len(), span);
        let mut out = Vec::with_capacity(expected_params.len());
        for (idx, &tp_id) in expected_params.iter().enumerate() {
            let tp_kind = self.resolved.type_params[tp_id.0 as usize].kind;
            match args.get(idx) {
                Some(TypeArg::Type(t)) => {
                    let lowered = self.lower_type_expr(*t);
                    if tp_kind == TypeParamKind::Row {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!(
                                    "`{name}` expects a row argument (`..R`) at position {}",
                                    idx + 1
                                ),
                            )
                            .with_primary_label(span, "expected row argument"),
                        );
                        out.push(GenericArg::RowTail(RowTail::Error));
                    } else {
                        out.push(GenericArg::Type(lowered));
                    }
                }
                Some(TypeArg::RowVar(row_use)) => {
                    let tail = self
                        .rf
                        .row_uses
                        .get(row_use)
                        .copied()
                        .map_or(RowTail::Error, RowTail::Param);
                    if tp_kind == TypeParamKind::Row {
                        out.push(GenericArg::RowTail(tail));
                    } else {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!(
                                    "`{name}` expects a type argument at position {}, found row variable",
                                    idx + 1
                                ),
                            )
                            .with_primary_label(span, "expected type argument"),
                        );
                        out.push(GenericArg::Type(self.state.tys.error));
                    }
                }
                None => {
                    if tp_kind == TypeParamKind::Row {
                        out.push(GenericArg::RowTail(RowTail::Error));
                    } else {
                        out.push(GenericArg::Type(self.state.tys.error));
                    }
                }
            }
        }
        out
    }

    pub(super) fn lower_type_expr(&mut self, ty_id: TypeExprId) -> TyId {
        let span = self.hir.source_map.type_span(ty_id);
        match &self.hir.types[ty_id] {
            TypeExpr::Unit => self.state.tys.unit,
            TypeExpr::Error => self.state.tys.error,
            TypeExpr::Tuple(elems) => {
                let ts: Vec<TyId> = elems.iter().map(|&e| self.lower_type_expr(e)).collect();
                self.state.tys.alloc(TyKind::Tuple(ts))
            }
            TypeExpr::Record { fields, tail } => {
                let row_tail = if let Some(row_use) = tail {
                    self.rf
                        .row_uses
                        .get(row_use)
                        .copied()
                        .map_or(RowTail::Error, RowTail::Param)
                } else {
                    RowTail::Closed
                };
                let mut map = fx_index_map();
                for &(k, v) in fields {
                    let vty = self.lower_type_expr(v);
                    if map.insert(k, vty).is_some() {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "duplicate field `{}` in record type",
                                    self.interner.resolve(k)
                                ),
                            )
                            .with_primary_label(span, "duplicate record field"),
                        );
                    }
                }
                self.state
                    .tys
                    .alloc(TyKind::Record(RecordRow::open(map, row_tail)))
            }
            TypeExpr::Variant { cases, tail } => {
                let row_tail = if let Some(row_use) = tail {
                    self.rf
                        .row_uses
                        .get(row_use)
                        .copied()
                        .map_or(RowTail::Error, RowTail::Param)
                } else {
                    RowTail::Closed
                };
                let mut map = fx_index_map();
                for &(tag, payload) in cases {
                    let pty = payload.map(|p| self.lower_type_expr(p));
                    if map.insert(tag, pty).is_some() {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "duplicate variant tag `#{}` in variant type",
                                    self.interner.resolve(tag)
                                ),
                            )
                            .with_primary_label(span, "duplicate variant tag"),
                        );
                    }
                }
                self.state
                    .tys
                    .alloc(TyKind::Variant(VariantRow::open(map, row_tail)))
            }
            TypeExpr::Fn {
                is_async,
                params,
                ret,
                effects,
            } => {
                let ps: Vec<TyId> = params.iter().map(|&p| self.lower_type_expr(p)).collect();
                let r = self.lower_type_expr(*ret);
                let effs = self.lower_effects(effects, span);
                self.state.tys.alloc(TyKind::Fn {
                    is_async: *is_async,
                    params: ps,
                    ret: r,
                    effects: effs,
                })
            }
            TypeExpr::Path { args, .. } => {
                if let Some(&lid) = self.rf.type_local_candidates.get(&ty_id)
                    && let Some(&ComptimeValue::TypeVal(concrete)) =
                        self.body.comptime_env.locals.get(&lid)
                {
                    if !args.is_empty() {
                        let name = self
                            .interner
                            .resolve(self.rf.locals[lid.0 as usize].name)
                            .to_owned();
                        self.check_type_arg_count(args, &name, 0, span);
                    }
                    return concrete;
                }
                let res = self.rf.type_res.get(&ty_id).copied().unwrap_or(Res::Error);
                match res {
                    Res::TypeParam(tp_id) => {
                        if !args.is_empty() {
                            let name = self
                                .interner
                                .resolve(self.resolved.type_params[tp_id.0 as usize].name)
                                .to_owned();
                            self.check_type_arg_count(args, &name, 0, span);
                        }
                        if let Some(&concrete) = self.body.comptime_env.type_params.get(&tp_id) {
                            concrete
                        } else {
                            self.state.tys.alloc(TyKind::Param(tp_id))
                        }
                    }
                    Res::Local(lid) => {
                        if !args.is_empty() {
                            let name = self
                                .interner
                                .resolve(self.rf.locals[lid.0 as usize].name)
                                .to_owned();
                            self.check_type_arg_count(args, &name, 0, span);
                        }
                        if let Some(ComptimeValue::TypeVal(concrete)) =
                            self.body.comptime_env.locals.get(&lid)
                        {
                            *concrete
                        } else {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    "local variable is not a compile-time `type` value",
                                )
                                .with_primary_label(span, "expected compile-time type"),
                            );
                            self.state.tys.error
                        }
                    }
                    Res::Prim(PrimTy::Unit) => {
                        self.check_type_arg_count(args, "Unit", 0, span);
                        self.state.tys.unit
                    }
                    Res::Prim(PrimTy::Never) => {
                        self.check_type_arg_count(args, "Never", 0, span);
                        self.state.tys.never
                    }
                    Res::Prim(PrimTy::Bool) => {
                        self.check_type_arg_count(args, "Bool", 0, span);
                        self.state.tys.bool
                    }
                    Res::Prim(PrimTy::Int) => {
                        self.check_type_arg_count(args, "Int", 0, span);
                        self.state.tys.int
                    }
                    Res::Prim(PrimTy::Float) => {
                        self.check_type_arg_count(args, "Float", 0, span);
                        self.state.tys.float
                    }
                    Res::Prim(PrimTy::BigInt) => {
                        self.check_type_arg_count(args, "BigInt", 0, span);
                        self.state.tys.bigint
                    }
                    Res::Prim(PrimTy::String) => {
                        self.check_type_arg_count(args, "String", 0, span);
                        self.state.tys.string
                    }
                    Res::Prim(PrimTy::Array) => {
                        self.check_type_arg_count(args, "Array", 1, span);
                        let elem = self.require_type_arg(args, 0, "Array", 1, span);
                        self.state.tys.alloc(TyKind::Array(elem))
                    }
                    Res::Prim(PrimTy::Dict) => {
                        self.check_type_arg_count(args, "Dict", 2, span);
                        let k = self.require_type_arg(args, 0, "Dict", 2, span);
                        let v = self.require_type_arg(args, 1, "Dict", 2, span);
                        self.state.tys.alloc(TyKind::Dict(k, v))
                    }
                    Res::Prim(PrimTy::Option) => {
                        self.check_type_arg_count(args, "Option", 1, span);
                        let inner = self.require_type_arg(args, 0, "Option", 1, span);
                        self.state.tys.option_of(inner, self.interner)
                    }
                    Res::Prim(PrimTy::Result) => {
                        self.check_type_arg_count(args, "Result", 2, span);
                        let ok = self.require_type_arg(args, 0, "Result", 2, span);
                        let err = self.require_type_arg(args, 1, "Result", 2, span);
                        self.state.tys.result_of(ok, err, self.interner)
                    }
                    Res::Prim(PrimTy::Task) => {
                        self.check_type_arg_count(args, "Task", 2, span);
                        let ok = self.require_type_arg(args, 0, "Task", 2, span);
                        let err = self.require_type_arg(args, 1, "Task", 2, span);
                        self.state.tys.alloc(TyKind::Task { ok, err })
                    }
                    Res::Def(DefKind::TypeAlias, def_id) => {
                        if self.decls.unguarded_bad.contains(&def_id) {
                            return self.state.tys.error;
                        }
                        let name = self.resolved.defs[def_id.0 as usize]
                            .name
                            .display(self.interner)
                            .into_owned();
                        let tp_ids = self
                            .resolved
                            .item_type_params
                            .get(&def_id)
                            .cloned()
                            .unwrap_or_default();
                        let gargs = self.lower_generic_args(args, &tp_ids, &name, span);

                        let is_rec = self.decls.recursive_aliases.contains(&def_id)
                            || self
                                .state
                                .tys
                                .alias_defs
                                .get(&def_id)
                                .is_some_and(|i| i.is_recursive);
                        if is_rec {
                            self.state.tys.alloc(TyKind::Alias {
                                def_id,
                                args: gargs,
                            })
                        } else {
                            let target = if self.decls.alias_exprs.contains_key(&def_id) {
                                self.resolve_alias_target(def_id)
                            } else {
                                self.state
                                    .tys
                                    .alias_defs
                                    .get(&def_id)
                                    .map_or(self.state.tys.error, |i| i.target)
                            };
                            self.state.tys.substitute(target, &tp_ids, &gargs)
                        }
                    }
                    Res::Def(DefKind::OpaqueType, def_id) => {
                        let name = self.resolved.defs[def_id.0 as usize]
                            .name
                            .display(self.interner)
                            .into_owned();
                        let tp_ids = self
                            .resolved
                            .item_type_params
                            .get(&def_id)
                            .cloned()
                            .unwrap_or_default();
                        let gargs = self.lower_generic_args(args, &tp_ids, &name, span);
                        self.state.tys.alloc(TyKind::Opaque {
                            def_id,
                            args: gargs,
                        })
                    }
                    Res::Def(DefKind::ExternType, def_id) => {
                        let name = self.resolved.defs[def_id.0 as usize]
                            .name
                            .display(self.interner)
                            .into_owned();
                        let tp_ids = self
                            .resolved
                            .item_type_params
                            .get(&def_id)
                            .cloned()
                            .unwrap_or_default();
                        let gargs = self.lower_generic_args(args, &tp_ids, &name, span);
                        self.state.tys.alloc(TyKind::Extern {
                            def_id,
                            args: gargs,
                        })
                    }
                    Res::StdType(StdBuiltinType::Unknown) => {
                        self.check_type_arg_count(args, "Unknown", 0, span);
                        self.state.tys.alloc(TyKind::Unknown)
                    }
                    Res::StdType(StdBuiltinType::JsonValue) => {
                        self.check_type_arg_count(args, "Json::Value", 0, span);
                        self.state.tys.json_value_ty(self.interner)
                    }
                    Res::Error => self.state.tys.error,
                    _ => self.state.tys.error,
                }
            }
        }
    }

    pub(crate) fn instantiate_fn(
        &mut self,
        def_id: DefId,
        call_expr: Option<(ExprId, &[TypeArg])>,
        span: Span,
    ) -> TyId {
        self.instantiate_fn_inner(def_id, call_expr, false, span)
    }

    pub(super) fn instantiate_fn_value(&mut self, def_id: DefId, span: Span) -> TyId {
        self.instantiate_fn_inner(def_id, None, true, span)
    }

    pub(super) fn instantiate_fn_inner(
        &mut self,
        def_id: DefId,
        call_expr: Option<(ExprId, &[TypeArg])>,
        pin_all_effects: bool,
        span: Span,
    ) -> TyId {
        let Some(scheme) = self.state.fn_schemes.get(&def_id).cloned() else {
            return self
                .state
                .def_tys
                .get(&def_id)
                .copied()
                .unwrap_or(self.state.tys.error);
        };
        if scheme.type_params.is_empty() {
            if let Some((_, targs)) = call_expr
                && !targs.is_empty()
            {
                let name = self.resolved.defs[def_id.0 as usize]
                    .name
                    .display(self.interner)
                    .into_owned();
                self.check_type_arg_count(targs, &name, 0, span);
            }
            return scheme.ty;
        }

        let mut ty_map: FxIndexMap<TypeParamId, TyId> = fx_index_map();
        let mut rec_map: FxIndexMap<TypeParamId, RecordRow> = fx_index_map();
        let mut var_map: FxIndexMap<TypeParamId, VariantRow> = fx_index_map();
        let mut eff_map: FxIndexMap<TypeParamId, EffectRow> = fx_index_map();

        let explicit = call_expr.filter(|(_, targs)| !targs.is_empty());
        if let Some((_, targs)) = explicit {
            let name = self.resolved.defs[def_id.0 as usize]
                .name
                .display(self.interner)
                .into_owned();
            self.check_type_arg_count(targs, &name, scheme.type_params.len(), span);
            for (idx, &tp) in scheme.type_params.iter().enumerate() {
                let kind = self.resolved.type_params[tp.0 as usize].kind;
                match targs.get(idx) {
                    Some(TypeArg::Type(t)) => {
                        let lowered = self.lower_type_expr(*t);
                        if kind == TypeParamKind::Row {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    format!(
                                        "`{name}` expects a row argument (`..R`) at position {}",
                                        idx + 1
                                    ),
                                )
                                .with_primary_label(span, "expected row argument"),
                            );
                            rec_map.insert(tp, RecordRow::open(fx_index_map(), RowTail::Error));
                            var_map.insert(tp, VariantRow::open(fx_index_map(), RowTail::Error));
                            eff_map.insert(tp, EffectRow::new(None, None, EffectTail::Error));
                        } else {
                            ty_map.insert(tp, lowered);
                        }
                    }
                    Some(TypeArg::RowVar(row_use)) => {
                        if kind != TypeParamKind::Row {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    format!(
                                        "`{name}` expects a type argument at position {}, found row variable",
                                        idx + 1
                                    ),
                                )
                                .with_primary_label(span, "expected type argument"),
                            );
                            ty_map.insert(tp, self.state.tys.error);
                        } else {
                            let arg_tp = self.rf.row_uses.get(row_use).copied();
                            if let Some(arg_tp_id) = arg_tp
                                && let Some(req_lacks) = scheme.param_lacks.get(&tp)
                            {
                                let guaranteed = self.body.current_param_lacks.get(&arg_tp_id);
                                for &sym in req_lacks {
                                    if !guaranteed.is_some_and(|s| s.contains(&sym)) {
                                        self.state.diagnostics.push(
                                            Diagnostic::error(
                                                ErrorCode::E0311,
                                                format!(
                                                    "row argument is not guaranteed to lack label `{}` required by `{name}`",
                                                    self.interner.resolve(sym)
                                                ),
                                            )
                                            .with_primary_label(span, "missing lacks constraint"),
                                        );
                                    }
                                }
                            }
                            let tail = arg_tp.map_or(RowTail::Error, RowTail::Param);
                            rec_map.insert(tp, RecordRow::open(fx_index_map(), tail));
                            var_map.insert(tp, VariantRow::open(fx_index_map(), tail));
                            let eff_tail = arg_tp.map_or(EffectTail::Error, EffectTail::Param);
                            eff_map.insert(tp, EffectRow::new(None, None, eff_tail));
                        }
                    }
                    None => {
                        if kind == TypeParamKind::Row {
                            let rk = scheme
                                .row_kinds
                                .get(&tp)
                                .copied()
                                .unwrap_or(RowKind::Record);
                            let lacks = scheme
                                .param_lacks
                                .get(&tp)
                                .cloned()
                                .unwrap_or_else(fx_index_set);
                            let rv = self.unify.fresh_row_var(rk, lacks);
                            rec_map.insert(tp, RecordRow::open(fx_index_map(), RowTail::Infer(rv)));
                            var_map
                                .insert(tp, VariantRow::open(fx_index_map(), RowTail::Infer(rv)));
                            if scheme.effect_params.contains(&tp) {
                                let ev = if pin_all_effects
                                    || scheme.container_effect_params.contains(&tp)
                                {
                                    self.unify.fresh_eff_var_pinned_with_ctx()
                                } else {
                                    self.unify.fresh_eff_var()
                                };
                                if scheme.row_kinds.get(&tp) == Some(&RowKind::Variant) {
                                    self.unify.link_eff_var_throw_row(ev, rv);
                                }
                                eff_map
                                    .insert(tp, EffectRow::new(None, None, EffectTail::Infer(ev)));
                            }
                        } else {
                            let fv = self.unify.fresh_var(&mut self.state.tys);
                            ty_map.insert(tp, fv);
                        }
                    }
                }
            }
        } else {
            for &tp in &scheme.type_params {
                let kind = self.resolved.type_params[tp.0 as usize].kind;
                if kind == TypeParamKind::Row {
                    let rk = scheme
                        .row_kinds
                        .get(&tp)
                        .copied()
                        .unwrap_or(RowKind::Record);
                    let lacks = scheme
                        .param_lacks
                        .get(&tp)
                        .cloned()
                        .unwrap_or_else(fx_index_set);
                    let rv = self.unify.fresh_row_var(rk, lacks);
                    rec_map.insert(tp, RecordRow::open(fx_index_map(), RowTail::Infer(rv)));
                    var_map.insert(tp, VariantRow::open(fx_index_map(), RowTail::Infer(rv)));
                    if scheme.effect_params.contains(&tp) {
                        let ev = if pin_all_effects || scheme.container_effect_params.contains(&tp)
                        {
                            self.unify.fresh_eff_var_pinned_with_ctx()
                        } else {
                            self.unify.fresh_eff_var()
                        };
                        if scheme.row_kinds.get(&tp) == Some(&RowKind::Variant) {
                            self.unify.link_eff_var_throw_row(ev, rv);
                        }
                        eff_map.insert(tp, EffectRow::new(None, None, EffectTail::Infer(ev)));
                    }
                } else {
                    let fv = self.unify.fresh_var(&mut self.state.tys);
                    ty_map.insert(tp, fv);
                }
            }
        }

        self.state
            .tys
            .substitute_maps(scheme.ty, &ty_map, &rec_map, &var_map, &eff_map)
    }
}
