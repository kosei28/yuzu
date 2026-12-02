//! Structural type predicates (`Eq`, `Dict` key validity, and concreteness).

use yuzu_base::{FxIndexSet, Span, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_resolve::StdBuiltinFn;

use crate::ty::{CanonTy, EffectTail, GenericArg, RowTail, TyId, TyKind, TyResolver};

use super::Checker;

impl Checker<'_> {
    pub(super) fn is_eq_type(&mut self, id: TyId) -> bool {
        let mut seen = fx_index_set();
        self.is_eq_type_inner(id, &mut seen, 0)
    }

    pub(super) fn is_eq_type_inner(
        &mut self,
        id: TyId,
        seen: &mut FxIndexSet<CanonTy>,
        depth: u32,
    ) -> bool {
        if depth >= 64 {
            return false;
        }
        let id = self.unify.resolve(&self.state.tys, id);
        let Some(key) = self.unify.canonical_ty_exact(&self.state.tys, id, 64) else {
            return false;
        };
        if !seen.insert(key.clone()) {
            // Coinductive: recursive data types (e.g. Json::Value, List<Int>) are Eq if components are Eq
            return true;
        }
        let res = match self.state.tys.get(id).clone() {
            TyKind::Unit
            | TyKind::Never
            | TyKind::Bool
            | TyKind::Int
            | TyKind::Float
            | TyKind::BigInt
            | TyKind::String
            | TyKind::Error => true,
            TyKind::Tuple(elems) => elems
                .into_iter()
                .all(|e| self.is_eq_type_inner(e, seen, depth + 1)),
            TyKind::Array(elem) => self.is_eq_type_inner(elem, seen, depth + 1),
            TyKind::Dict(k, v) => {
                self.is_dict_key_type(k) && self.is_eq_type_inner(v, seen, depth + 1)
            }
            TyKind::Record(row) => {
                let flat = self.unify.normalize_record_row(&row);
                matches!(flat.tail, RowTail::Closed)
                    && flat
                        .fields
                        .values()
                        .all(|&v| self.is_eq_type_inner(v, seen, depth + 1))
            }
            TyKind::Variant(row) => {
                let flat = self.unify.normalize_variant_row(&row);
                matches!(flat.tail, RowTail::Closed)
                    && flat
                        .cases
                        .values()
                        .flatten()
                        .all(|&v| self.is_eq_type_inner(v, seen, depth + 1))
            }
            TyKind::Alias { def_id, args } => {
                if let Some(info) = self.state.tys.alias_defs.get(&def_id).cloned() {
                    let expanded = self
                        .state
                        .tys
                        .substitute(info.target, &info.type_params, &args);
                    self.is_eq_type_inner(expanded, seen, depth + 1)
                } else {
                    false
                }
            }
            TyKind::Opaque { def_id, args } => {
                if let Some(info) = self.state.tys.opaque_defs.get(&def_id).cloned()
                    && self.body.transparent_scopes.contains(&info.owner)
                {
                    let expanded =
                        self.state
                            .tys
                            .substitute(info.underlying, &info.type_params, &args);
                    self.is_eq_type_inner(expanded, seen, depth + 1)
                } else {
                    false
                }
            }
            TyKind::Fn { .. }
            | TyKind::Task { .. }
            | TyKind::Extern { .. }
            | TyKind::Unknown
            | TyKind::Param(_)
            | TyKind::Infer(_) => false,
        };
        seen.shift_remove(&key);
        res
    }

    pub(super) fn is_dict_key_type(&mut self, id: TyId) -> bool {
        self.is_dict_key_type_inner(id, 0)
    }

    pub(super) fn is_dict_key_type_inner(&mut self, id: TyId, depth: u32) -> bool {
        if depth >= 64 {
            return false;
        }
        let id = self.unify.resolve(&self.state.tys, id);
        match self.state.tys.get(id).clone() {
            TyKind::Unit
            | TyKind::Never
            | TyKind::Bool
            | TyKind::Int
            | TyKind::Float
            | TyKind::BigInt
            | TyKind::String
            | TyKind::Error => true,
            TyKind::Alias { def_id, args } => {
                if let Some(info) = self.state.tys.alias_defs.get(&def_id).cloned() {
                    let expanded = self
                        .state
                        .tys
                        .substitute(info.target, &info.type_params, &args);
                    self.is_dict_key_type_inner(expanded, depth + 1)
                } else {
                    false
                }
            }
            TyKind::Opaque { def_id, args } => {
                if let Some(info) = self.state.tys.opaque_defs.get(&def_id).cloned()
                    && self.body.transparent_scopes.contains(&info.owner)
                {
                    let expanded =
                        self.state
                            .tys
                            .substitute(info.underlying, &info.type_params, &args);
                    self.is_dict_key_type_inner(expanded, depth + 1)
                } else {
                    false
                }
            }
            TyKind::Tuple(_)
            | TyKind::Array(_)
            | TyKind::Dict(_, _)
            | TyKind::Record(_)
            | TyKind::Variant(_)
            | TyKind::Fn { .. }
            | TyKind::Task { .. }
            | TyKind::Extern { .. }
            | TyKind::Unknown
            | TyKind::Param(_)
            | TyKind::Infer(_) => false,
        }
    }

    pub(super) fn record_dict_key_check_from_builtin(
        &mut self,
        builtin: StdBuiltinFn,
        fn_ty: TyId,
        span: Span,
    ) {
        let key_ty = match (builtin, self.state.tys.get(fn_ty)) {
            (StdBuiltinFn::DictEmpty, TyKind::Fn { ret, .. }) => match self.state.tys.get(*ret) {
                TyKind::Dict(k, _) => Some(*k),
                _ => None,
            },
            (StdBuiltinFn::DictGet | StdBuiltinFn::DictSet, TyKind::Fn { params, .. }) => {
                params.get(1).copied()
            }
            _ => None,
        };
        if let Some(k) = key_ty {
            self.body.pending_dict_key_checks.push((k, span));
        }
    }

    pub(super) fn flush_dict_key_checks(&mut self) {
        let checks = std::mem::take(&mut self.body.pending_dict_key_checks);
        for (key_ty, span) in checks {
            let resolved = self.unify.resolve(&self.state.tys, key_ty);
            if matches!(self.state.tys.get(resolved), TyKind::Infer(_)) {
                continue;
            }
            if !self.is_dict_key_type(resolved) {
                let norm = self.unify.normalize(&mut self.state.tys, resolved);
                let found = self.state.tys.display(norm, self.interner);
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0341,
                        format!("type `{found}` cannot be used as a `Dict` key"),
                    )
                    .with_primary_label(
                        span,
                        "Dict keys must be primitive value types (`Bool`, `Int`, `Float`, `BigInt`, `String`, or `Unit`)",
                    ),
                );
            }
        }
    }

    pub(crate) fn is_concrete_ty(&mut self, ty: TyId) -> bool {
        let mut seen = fx_index_set();
        self.is_concrete_ty_inner(ty, &mut seen)
    }

    pub(super) fn is_concrete_ty_inner(&mut self, ty: TyId, seen: &mut FxIndexSet<TyId>) -> bool {
        let r = self.unify.resolve(&self.state.tys, ty);
        if !seen.insert(r) {
            return true;
        }
        let ok = match self.state.tys.get(r).clone() {
            TyKind::Infer(_) | TyKind::Param(_) => false,
            TyKind::Unit
            | TyKind::Never
            | TyKind::Bool
            | TyKind::Int
            | TyKind::Float
            | TyKind::BigInt
            | TyKind::String
            | TyKind::Unknown
            | TyKind::Error => true,
            TyKind::Tuple(xs) => xs.into_iter().all(|x| self.is_concrete_ty_inner(x, seen)),
            TyKind::Array(x) => self.is_concrete_ty_inner(x, seen),
            TyKind::Dict(k, v) => {
                self.is_concrete_ty_inner(k, seen) && self.is_concrete_ty_inner(v, seen)
            }
            TyKind::Task { ok, err } => {
                self.is_concrete_ty_inner(ok, seen) && self.is_concrete_ty_inner(err, seen)
            }
            TyKind::Record(row) => {
                let flat = self.unify.normalize_record_row(&row);
                matches!(flat.tail, RowTail::Closed)
                    && flat
                        .fields
                        .values()
                        .all(|&v| self.is_concrete_ty_inner(v, seen))
            }
            TyKind::Variant(row) => {
                let flat = self.unify.normalize_variant_row(&row);
                matches!(flat.tail, RowTail::Closed)
                    && flat
                        .cases
                        .values()
                        .flatten()
                        .all(|&v| self.is_concrete_ty_inner(v, seen))
            }
            TyKind::Fn {
                params,
                ret,
                effects,
                ..
            } => {
                let eff = self.unify.normalize_effect_row(&effects);
                let ask_ok = eff.ask.as_ref().is_none_or(|r| {
                    let flat = self.unify.normalize_record_row(r);
                    matches!(flat.tail, RowTail::Closed)
                        && flat
                            .fields
                            .values()
                            .all(|&v| self.is_concrete_ty_inner(v, seen))
                });
                let throw_ok = eff.throw.as_ref().is_none_or(|v| {
                    let flat = self.unify.normalize_variant_row(v);
                    matches!(flat.tail, RowTail::Closed)
                        && flat
                            .cases
                            .values()
                            .flatten()
                            .all(|&p| self.is_concrete_ty_inner(p, seen))
                });
                eff.tail == EffectTail::Closed
                    && ask_ok
                    && throw_ok
                    && params
                        .into_iter()
                        .all(|p| self.is_concrete_ty_inner(p, seen))
                    && self.is_concrete_ty_inner(ret, seen)
            }
            TyKind::Opaque { args, .. }
            | TyKind::Extern { args, .. }
            | TyKind::Alias { args, .. } => args
                .into_iter()
                .all(|a| self.is_concrete_generic_arg(a, seen)),
        };
        seen.shift_remove(&r);
        ok
    }

    fn is_concrete_generic_arg(&mut self, arg: GenericArg, seen: &mut FxIndexSet<TyId>) -> bool {
        match arg {
            GenericArg::Type(t) => self.is_concrete_ty_inner(t, seen),
            GenericArg::RecordRow(rr) => {
                let flat = self.unify.normalize_record_row(&rr);
                matches!(flat.tail, RowTail::Closed)
                    && flat
                        .fields
                        .values()
                        .all(|&v| self.is_concrete_ty_inner(v, seen))
            }
            GenericArg::VariantRow(vr) => {
                let flat = self.unify.normalize_variant_row(&vr);
                matches!(flat.tail, RowTail::Closed)
                    && flat
                        .cases
                        .values()
                        .flatten()
                        .all(|&v| self.is_concrete_ty_inner(v, seen))
            }
            GenericArg::EffectRow(er) => {
                let flat = self.unify.normalize_effect_row(&er);
                matches!(flat.tail, EffectTail::Closed)
                    && flat.ask.as_ref().is_none_or(|ar| {
                        let r = self.unify.normalize_record_row(ar);
                        matches!(r.tail, RowTail::Closed)
                            && r.fields
                                .values()
                                .all(|&v| self.is_concrete_ty_inner(v, seen))
                    })
                    && flat.throw.as_ref().is_none_or(|vr| {
                        let v = self.unify.normalize_variant_row(vr);
                        matches!(v.tail, RowTail::Closed)
                            && v.cases
                                .values()
                                .flatten()
                                .all(|&p| self.is_concrete_ty_inner(p, seen))
                    })
            }
            GenericArg::VariantAndEffect(vr, er) => {
                self.is_concrete_generic_arg(GenericArg::VariantRow(vr), seen)
                    && self.is_concrete_generic_arg(GenericArg::EffectRow(er), seen)
            }
            GenericArg::RowTail(rt) => match self.unify.resolve_row_tail_arg(rt) {
                GenericArg::RowTail(tail) => matches!(tail, RowTail::Closed),
                other => self.is_concrete_generic_arg(other, seen),
            },
        }
    }
}
