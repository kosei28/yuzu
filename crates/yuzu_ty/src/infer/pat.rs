//! Pattern binding, refutability, catch-all detection, and variant tag tracking.

use yuzu_base::{FxIndexSet, Symbol, fx_index_map, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::*;

use crate::tir::*;
use crate::ty::{RecordRow, RowKind, RowTail, TyId, TyKind, VariantRow};

use super::Checker;

impl Checker<'_> {
    pub(super) fn record_handled_variant_tags(
        &self,
        pat_id: PatId,
        handled: &mut FxIndexSet<Symbol>,
    ) {
        match &self.hir.pats[pat_id] {
            Pat::Variant { tag, payload } => {
                let payload_irref = payload.is_none_or(|p| self.is_pat_irrefutable(p));
                if payload_irref {
                    handled.insert(*tag);
                }
            }
            Pat::Or(alts) => {
                for &alt in alts {
                    self.record_handled_variant_tags(alt, handled);
                }
            }
            _ => {}
        }
    }

    pub(super) fn is_pat_irrefutable(&self, pat_id: PatId) -> bool {
        match &self.hir.pats[pat_id] {
            Pat::Wildcard | Pat::Ident(_) | Pat::Error => true,
            Pat::Tuple(elems) => elems.iter().all(|&e| self.is_pat_irrefutable(e)),
            Pat::Record { fields, .. } => {
                fields.iter().all(|&(_, sub)| self.is_pat_irrefutable(sub))
            }
            Pat::Literal(Literal::Unit) => true,
            Pat::Literal(_) | Pat::Variant { .. } | Pat::Or(_) => false,
        }
    }

    pub(super) fn is_pat_catch_all(&self, pat_id: PatId) -> bool {
        match &self.hir.pats[pat_id] {
            Pat::Wildcard | Pat::Ident(_) | Pat::Error => true,
            Pat::Or(alts) => alts.iter().any(|&a| self.is_pat_catch_all(a)),
            _ => false,
        }
    }

    pub(super) fn bind_pat_ty(&mut self, pat_id: PatId, ty: TyId, allow_refutable: bool) -> TirPat {
        let span = self.hir.source_map.pat_span(pat_id);
        let ty_head = self.expand_head(ty);
        match &self.hir.pats[pat_id] {
            Pat::Wildcard => TirPat::Wildcard,
            Pat::Ident(sym) => {
                if let Some(&lid) = self.rf.pat_locals.get(&pat_id) {
                    if let Some(&prev_ty) = self.local_tys.get(&lid) {
                        // Same LocalId bound across `|` OR pattern alternatives cannot adapt ABI.
                        self.unify_in_container(prev_ty, ty, span);
                    } else {
                        self.local_tys.insert(lid, ty);
                    }
                    TirPat::Ident(lid, *sym)
                } else {
                    TirPat::Wildcard
                }
            }
            Pat::Literal(lit) => {
                if !allow_refutable && !matches!(lit, Literal::Unit) {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0300,
                            "refutable pattern (literal) is not allowed in `let` / `for` binding",
                        )
                        .with_primary_label(span, "refutable pattern"),
                    );
                }
                let lit_ty = match lit {
                    Literal::Unit => self.state.tys.unit,
                    Literal::Bool(_) => self.state.tys.bool,
                    Literal::Int(_) => self.state.tys.int,
                    Literal::Float(_) => self.state.tys.float,
                    Literal::BigInt(_) => self.state.tys.bigint,
                    Literal::String(_) => self.state.tys.string,
                };
                self.unify(ty, lit_ty, span);
                TirPat::Literal(lit.clone())
            }
            Pat::Variant { tag, payload } => {
                if !allow_refutable {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0300,
                            "refutable pattern (variant) is not allowed in `let` / `for` binding",
                        )
                        .with_primary_label(span, "refutable pattern"),
                    );
                }
                match self.state.tys.get(ty_head).clone() {
                    TyKind::Variant(row) => {
                        let flat = self.unify.normalize_variant_row(&row);
                        if let Some(&case_payload) = flat.cases.get(tag) {
                            let tir_sub = match (case_payload, payload) {
                                (Some(pty), Some(sub_pat)) => {
                                    Some(Box::new(self.bind_pat_ty(*sub_pat, pty, allow_refutable)))
                                }
                                (None, None) => None,
                                (None, Some(sub_pat)) => {
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0312,
                                            format!(
                                                "variant tag `#{}` has no payload",
                                                self.interner.resolve(*tag)
                                            ),
                                        )
                                        .with_primary_label(span, "unexpected payload pattern"),
                                    );
                                    Some(Box::new(self.bind_pat_ty(
                                        *sub_pat,
                                        self.state.tys.error,
                                        allow_refutable,
                                    )))
                                }
                                (Some(_), None) => {
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0312,
                                            format!(
                                                "variant tag `#{}` requires a payload pattern",
                                                self.interner.resolve(*tag)
                                            ),
                                        )
                                        .with_primary_label(span, "missing payload pattern"),
                                    );
                                    None
                                }
                            };
                            TirPat::Variant {
                                tag: *tag,
                                payload: tir_sub,
                            }
                        } else if matches!(flat.tail, RowTail::Infer(_)) {
                            let pty = payload.map(|_| self.unify.fresh_var(&mut self.state.tys));
                            let mut lacks = fx_index_set();
                            lacks.insert(*tag);
                            let rv = self.unify.fresh_row_var(RowKind::Variant, lacks);
                            let mut cases = fx_index_map();
                            cases.insert(*tag, pty);
                            let req = self.state.tys.alloc(TyKind::Variant(VariantRow::open(
                                cases,
                                RowTail::Infer(rv),
                            )));
                            self.unify(ty_head, req, span);
                            let tir_sub = match (pty, payload) {
                                (Some(t), Some(sub)) => {
                                    Some(Box::new(self.bind_pat_ty(*sub, t, allow_refutable)))
                                }
                                _ => None,
                            };
                            TirPat::Variant {
                                tag: *tag,
                                payload: tir_sub,
                            }
                        } else {
                            let found = self.state.tys.display(ty_head, self.interner);
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    format!(
                                        "variant type `{found}` has no case `#{}`",
                                        self.interner.resolve(*tag)
                                    ),
                                )
                                .with_primary_label(span, "unknown variant tag in pattern"),
                            );
                            let tir_sub = payload.map(|sub| {
                                Box::new(self.bind_pat_ty(
                                    sub,
                                    self.state.tys.error,
                                    allow_refutable,
                                ))
                            });
                            TirPat::Variant {
                                tag: *tag,
                                payload: tir_sub,
                            }
                        }
                    }
                    TyKind::Infer(_) => {
                        let pty = payload.map(|_| self.unify.fresh_var(&mut self.state.tys));
                        let mut lacks = fx_index_set();
                        lacks.insert(*tag);
                        let rv = self.unify.fresh_row_var(RowKind::Variant, lacks);
                        let mut cases = fx_index_map();
                        cases.insert(*tag, pty);
                        let req = self
                            .state
                            .tys
                            .alloc(TyKind::Variant(VariantRow::open(cases, RowTail::Infer(rv))));
                        self.unify(ty_head, req, span);
                        let tir_sub = match (pty, payload) {
                            (Some(t), Some(sub)) => {
                                Some(Box::new(self.bind_pat_ty(*sub, t, allow_refutable)))
                            }
                            _ => None,
                        };
                        TirPat::Variant {
                            tag: *tag,
                            payload: tir_sub,
                        }
                    }
                    TyKind::Error => {
                        let tir_sub = payload.map(|sub| {
                            Box::new(self.bind_pat_ty(sub, self.state.tys.error, allow_refutable))
                        });
                        TirPat::Variant {
                            tag: *tag,
                            payload: tir_sub,
                        }
                    }
                    _ => {
                        let found = self.state.tys.display(ty_head, self.interner);
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!("variant pattern cannot match non-variant type `{found}`"),
                            )
                            .with_primary_label(span, "expected variant type"),
                        );
                        TirPat::Wildcard
                    }
                }
            }
            Pat::Tuple(elems) => {
                let elem_tys: Vec<TyId> = match self.state.tys.get(ty_head).clone() {
                    TyKind::Tuple(ts) if ts.len() == elems.len() => ts,
                    TyKind::Infer(_) => {
                        let fresh: Vec<TyId> = (0..elems.len())
                            .map(|_| self.unify.fresh_var(&mut self.state.tys))
                            .collect();
                        let tup = self.state.tys.alloc(TyKind::Tuple(fresh.clone()));
                        self.unify(ty_head, tup, span);
                        fresh
                    }
                    TyKind::Error => vec![self.state.tys.error; elems.len()],
                    _ => {
                        let found = self.state.tys.display(ty_head, self.interner);
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!("expected tuple pattern match against `{found}`"),
                            )
                            .with_primary_label(span, "tuple pattern mismatch"),
                        );
                        vec![self.state.tys.error; elems.len()]
                    }
                };
                let subs = elems
                    .iter()
                    .zip(elem_tys)
                    .map(|(&p, t)| self.bind_pat_ty(p, t, allow_refutable))
                    .collect();
                TirPat::Tuple(subs)
            }
            Pat::Record { fields, has_rest } => {
                let mut req_fields = fx_index_map();
                for &(name, sub_pat) in fields {
                    if req_fields.contains_key(&name) {
                        let sub_span = self.hir.source_map.pat_span(sub_pat);
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "duplicate field `{}` in record pattern",
                                    self.interner.resolve(name)
                                ),
                            )
                            .with_primary_label(sub_span, "duplicate record pattern field"),
                        );
                    } else {
                        let fty = self.unify.fresh_var(&mut self.state.tys);
                        req_fields.insert(name, fty);
                    }
                }
                let tail = if *has_rest {
                    let lacks: FxIndexSet<Symbol> = req_fields.keys().copied().collect();
                    let rv = self.unify.fresh_row_var(RowKind::Record, lacks);
                    RowTail::Infer(rv)
                } else {
                    RowTail::Closed
                };
                let req_rec = self
                    .state
                    .tys
                    .alloc(TyKind::Record(RecordRow::open(req_fields.clone(), tail)));
                self.unify(ty_head, req_rec, span);
                self.resolve_known_ask_captures();

                let mut tir_fields = Vec::with_capacity(fields.len());
                for &(name, sub_pat) in fields {
                    let fty = req_fields
                        .get(&name)
                        .copied()
                        .unwrap_or(self.state.tys.error);
                    let fty_norm = self.unify.normalize(&mut self.state.tys, fty);
                    tir_fields.push((name, self.bind_pat_ty(sub_pat, fty_norm, allow_refutable)));
                }
                TirPat::Record {
                    fields: tir_fields,
                    has_rest: *has_rest,
                }
            }
            Pat::Or(alts) => {
                if !allow_refutable {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0300,
                            "refutable pattern (`|`) is not allowed in `let` / `for` binding",
                        )
                        .with_primary_label(span, "refutable pattern"),
                    );
                }
                let tir_alts = alts
                    .iter()
                    .map(|&a| self.bind_pat_ty(a, ty, allow_refutable))
                    .collect();
                TirPat::Or(tir_alts)
            }
            Pat::Error => TirPat::Wildcard,
        }
    }
}
