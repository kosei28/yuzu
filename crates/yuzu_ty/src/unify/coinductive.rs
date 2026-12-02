//! Scoped depth and coinductive assumption guards for equi-recursive alias/opaque unification.

use yuzu_base::Span;
use yuzu_diagnostics::{Diagnostic, ErrorCode};

use crate::ty::{TyId, TyInterner};
use crate::unify::{ActivePairKey, UnifyTable};

const MAX_UNFOLD_DEPTH: u32 = 64;
const COINDUCTIVE_EXACT_DEPTH: u32 = 64;

impl UnifyTable {
    /// Execute `f` with `container_depth` incremented, guaranteeing restoration on exit.
    pub(crate) fn with_container_depth<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        self.container_depth += 1;
        let out = f(self);
        self.container_depth = self.container_depth.saturating_sub(1);
        out
    }

    /// Execute `f` with `fn_depth` incremented, guaranteeing restoration on exit.
    pub(crate) fn with_fn_depth<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        self.fn_depth += 1;
        let out = f(self);
        self.fn_depth = self.fn_depth.saturating_sub(1);
        out
    }

    /// Enter a directional coinductive assumption `(a, b)` for unfolding recursive aliases/opaques.
    /// Skips `f` when `(a, b)` is already active (coinductive success) or depth caps are exceeded.
    pub(super) fn with_coinductive_unfold(
        &mut self,
        tys: &mut TyInterner,
        a: TyId,
        b: TyId,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
        f: impl FnOnce(&mut Self, &mut TyInterner, &mut Vec<Diagnostic>),
    ) {
        let Some(pair) = self.try_enter_coinductive_pair(tys, a, b, span, diagnostics) else {
            return;
        };
        self.unfold_depth += 1;
        f(self, tys, diagnostics);
        self.unfold_depth = self.unfold_depth.saturating_sub(1);
        self.active_pairs.shift_remove(&*pair);
    }

    fn try_enter_coinductive_pair(
        &mut self,
        tys: &TyInterner,
        a: TyId,
        b: TyId,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<Box<ActivePairKey>> {
        if self.unfold_depth >= MAX_UNFOLD_DEPTH {
            diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0330,
                    "recursive type expansion exceeded maximum depth",
                )
                .with_primary_label(span, "non-regular or overly deep recursive type"),
            );
            return None;
        }
        let (Some(ca), Some(cb)) = (
            self.canonical_ty_exact(tys, a, COINDUCTIVE_EXACT_DEPTH),
            self.canonical_ty_exact(tys, b, COINDUCTIVE_EXACT_DEPTH),
        ) else {
            diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0330,
                    "recursive type exceeded maximum structural depth during unification",
                )
                .with_primary_label(span, "type too deeply nested for coinductive unification"),
            );
            return None;
        };
        let fn_bucket = u8::try_from(self.fn_depth.min(2)).unwrap_or(2);
        let pair = (ca, cb, self.container_depth > 0, fn_bucket);
        // Directional check only (`actual <: expected` is asymmetric for contravariant fn params).
        if self.active_pairs.contains(&pair) {
            return None;
        }
        self.active_pairs.insert(pair.clone());
        Some(Box::new(pair))
    }
}
