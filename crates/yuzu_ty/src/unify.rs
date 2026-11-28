//! Union-Find unification engine with occurs check and error poisoning.

use yuzu_base::{Interner, Span};
use yuzu_diagnostics::{Diagnostic, ErrorCode};

use crate::ty::{TyId, TyInterner, TyKind, TyVarId};

#[derive(Copy, Clone, Debug)]
enum VarState {
    Unbound,
    Linked(TyId),
}

/// Type unification table managing inference variables (`?T`).
#[derive(Clone, Debug, Default)]
pub struct UnifyTable {
    vars: Vec<VarState>,
}

impl UnifyTable {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    pub fn fresh_var(&mut self, tys: &mut TyInterner) -> TyId {
        let id = TyVarId(u32::try_from(self.vars.len()).unwrap_or(u32::MAX));
        self.vars.push(VarState::Unbound);
        tys.alloc(TyKind::Infer(id))
    }

    /// Follow inference links to the representative [`TyId`].
    #[must_use]
    pub fn resolve(&self, tys: &TyInterner, mut id: TyId) -> TyId {
        while let TyKind::Infer(v) = tys.get(id) {
            match self.vars.get(v.0 as usize) {
                Some(VarState::Linked(next)) => id = *next,
                _ => break,
            }
        }
        id
    }

    /// Recursively normalize all nested inference links inside `id`.
    pub fn normalize(&self, tys: &mut TyInterner, id: TyId) -> TyId {
        let id = self.resolve(tys, id);
        match tys.get(id).clone() {
            TyKind::Tuple(elems) => {
                let norm: Vec<TyId> = elems.into_iter().map(|e| self.normalize(tys, e)).collect();
                tys.alloc(TyKind::Tuple(norm))
            }
            TyKind::Array(elem) => {
                let norm = self.normalize(tys, elem);
                tys.alloc(TyKind::Array(norm))
            }
            TyKind::Dict(k, v) => {
                let nk = self.normalize(tys, k);
                let nv = self.normalize(tys, v);
                tys.alloc(TyKind::Dict(nk, nv))
            }
            TyKind::Task { ok, err } => {
                let nok = self.normalize(tys, ok);
                let nerr = self.normalize(tys, err);
                tys.alloc(TyKind::Task { ok: nok, err: nerr })
            }
            TyKind::Record(mut row) => {
                for val in row.fields.values_mut() {
                    *val = self.normalize(tys, *val);
                }
                tys.alloc(TyKind::Record(row))
            }
            TyKind::Variant(mut row) => {
                for payload in row.cases.values_mut().flatten() {
                    *payload = self.normalize(tys, *payload);
                }
                tys.alloc(TyKind::Variant(row))
            }
            TyKind::Fn {
                is_async,
                params,
                ret,
                effects,
            } => {
                let np: Vec<TyId> = params.into_iter().map(|p| self.normalize(tys, p)).collect();
                let nr = self.normalize(tys, ret);
                tys.alloc(TyKind::Fn {
                    is_async,
                    params: np,
                    ret: nr,
                    effects,
                })
            }
            _ => id,
        }
    }

    fn occurs(&self, tys: &TyInterner, needle: TyVarId, ty: TyId) -> bool {
        let ty = self.resolve(tys, ty);
        match tys.get(ty) {
            TyKind::Infer(v) => *v == needle,
            TyKind::Tuple(elems) => elems.iter().any(|&e| self.occurs(tys, needle, e)),
            TyKind::Array(elem) => self.occurs(tys, needle, *elem),
            TyKind::Dict(k, v) => self.occurs(tys, needle, *k) || self.occurs(tys, needle, *v),
            TyKind::Task { ok, err } => {
                self.occurs(tys, needle, *ok) || self.occurs(tys, needle, *err)
            }
            TyKind::Record(row) => row.fields.values().any(|&v| self.occurs(tys, needle, v)),
            TyKind::Variant(row) => row
                .cases
                .values()
                .flatten()
                .any(|&v| self.occurs(tys, needle, v)),
            TyKind::Fn { params, ret, .. } => {
                params.iter().any(|&p| self.occurs(tys, needle, p))
                    || self.occurs(tys, needle, *ret)
            }
            _ => false,
        }
    }

    /// Unify `expected` and `actual`, emitting structured diagnostics on mismatch.
    pub fn unify(
        &mut self,
        tys: &TyInterner,
        interner: &Interner,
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

        // Error poisoning: absorb silently to prevent cascading diagnostics
        if matches!(tys.get(a), TyKind::Error) || matches!(tys.get(b), TyKind::Error) {
            return;
        }

        // `Never` (diverging expressions like `return` / `throw`) unifies with any expected type
        if matches!(tys.get(a), TyKind::Never) || matches!(tys.get(b), TyKind::Never) {
            return;
        }

        match (tys.get(a).clone(), tys.get(b).clone()) {
            (TyKind::Infer(v), _) => {
                if self.occurs(tys, v, b) {
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0302,
                            "infinite type detected (occurs check)",
                        )
                        .with_primary_label(span, "cyclic type inference"),
                    );
                } else {
                    self.vars[v.0 as usize] = VarState::Linked(b);
                }
            }
            (_, TyKind::Infer(v)) => {
                if self.occurs(tys, v, a) {
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0302,
                            "infinite type detected (occurs check)",
                        )
                        .with_primary_label(span, "cyclic type inference"),
                    );
                } else {
                    self.vars[v.0 as usize] = VarState::Linked(a);
                }
            }
            (TyKind::Unit, TyKind::Unit)
            | (TyKind::Bool, TyKind::Bool)
            | (TyKind::Int, TyKind::Int)
            | (TyKind::Float, TyKind::Float)
            | (TyKind::BigInt, TyKind::BigInt)
            | (TyKind::String, TyKind::String) => {}
            (TyKind::Array(e1), TyKind::Array(e2)) => {
                self.unify(tys, interner, e1, e2, span, diagnostics);
            }
            (TyKind::Dict(k1, v1), TyKind::Dict(k2, v2)) => {
                self.unify(tys, interner, k1, k2, span, diagnostics);
                self.unify(tys, interner, v1, v2, span, diagnostics);
            }
            (TyKind::Task { ok: o1, err: e1 }, TyKind::Task { ok: o2, err: e2 }) => {
                self.unify(tys, interner, o1, o2, span, diagnostics);
                self.unify(tys, interner, e1, e2, span, diagnostics);
            }
            (TyKind::Tuple(t1), TyKind::Tuple(t2)) if t1.len() == t2.len() => {
                for (e1, e2) in t1.into_iter().zip(t2) {
                    self.unify(tys, interner, e1, e2, span, diagnostics);
                }
            }
            (TyKind::Record(r1), TyKind::Record(r2)) => {
                let mut missing = Vec::new();
                let mut extra = Vec::new();
                for (&k, &v1) in &r1.fields {
                    if let Some(&v2) = r2.fields.get(&k) {
                        self.unify(tys, interner, v1, v2, span, diagnostics);
                    } else {
                        missing.push(interner.resolve(k).to_owned());
                    }
                }
                for &k in r2.fields.keys() {
                    if !r1.fields.contains_key(&k) {
                        extra.push(interner.resolve(k).to_owned());
                    }
                }
                if !missing.is_empty() || !extra.is_empty() {
                    let mut parts = Vec::new();
                    if !missing.is_empty() {
                        parts.push(format!("missing field(s): {}", missing.join(", ")));
                    }
                    if !extra.is_empty() {
                        parts.push(format!("unexpected field(s): {}", extra.join(", ")));
                    }
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0310,
                            format!("record row mismatch: {}", parts.join("; ")),
                        )
                        .with_primary_label(span, "record fields do not match"),
                    );
                }
            }
            (TyKind::Variant(v1), TyKind::Variant(v2)) => {
                if v1.cases.len() != v2.cases.len() {
                    self.emit_mismatch(tys, interner, a, b, span, diagnostics);
                    return;
                }
                for (&tag, &p1) in &v1.cases {
                    match v2.cases.get(&tag) {
                        Some(&p2) => match (p1, p2) {
                            (Some(t1), Some(t2)) => {
                                self.unify(tys, interner, t1, t2, span, diagnostics);
                            }
                            (None, None) => {}
                            _ => {
                                diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0312,
                                        format!(
                                            "variant tag `#{}` payload mismatch",
                                            interner.resolve(tag)
                                        ),
                                    )
                                    .with_primary_label(span, "payload presence differs"),
                                );
                            }
                        },
                        None => {
                            self.emit_mismatch(tys, interner, a, b, span, diagnostics);
                            return;
                        }
                    }
                }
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
                    self.unify(tys, interner, x1, x2, span, diagnostics);
                }
                self.unify(tys, interner, r1, r2, span, diagnostics);
            }
            _ => {
                self.emit_mismatch(tys, interner, a, b, span, diagnostics);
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
