//! Cycle-guarded head expansion for `type` aliases and transparent `opaque type`s, plus
//! structural `Option<T>` extraction.

use yuzu_base::{FxIndexSet, Interner, fx_index_set};
use yuzu_resolve::ScopeOwner;

use crate::ty::canon::canonicalize_ty;
use crate::ty::fold::{NoopResolver, TyResolver};
use crate::ty::{JSON_VALUE_DEF_ID, RowTail, TyId, TyInterner, TyKind};

const MAX_HEAD_EXPANSION_STEPS: usize = 64;

/// Configurable cycle-guarded head expander for aliases and transparent opaques.
#[derive(Copy, Clone, Debug)]
pub struct HeadExpander<'a> {
    transparent_scopes: Option<&'a FxIndexSet<ScopeOwner>>,
    stop_at_json_value: bool,
}

impl<'a> HeadExpander<'a> {
    /// Expand aliases and any `opaque type` whose defining scope is in `transparent_scopes`.
    #[must_use]
    pub const fn transparent(transparent_scopes: &'a FxIndexSet<ScopeOwner>) -> Self {
        Self {
            transparent_scopes: Some(transparent_scopes),
            stop_at_json_value: false,
        }
    }

    /// Expand `type` aliases only, preserving all `opaque type` nominal boundaries.
    #[must_use]
    pub const fn aliases_only() -> Self {
        Self {
            transparent_scopes: None,
            stop_at_json_value: false,
        }
    }

    /// Expand `type` aliases except the built-in `Json::Value` alias, preserving all opaques.
    #[must_use]
    pub const fn aliases_except_json() -> Self {
        Self {
            transparent_scopes: None,
            stop_at_json_value: true,
        }
    }

    /// Repeatedly expand the head constructor of `id` while guarding against alias cycles.
    pub fn expand<R: TyResolver>(&self, tys: &mut TyInterner, resolver: &R, mut id: TyId) -> TyId {
        let mut seen = fx_index_set();
        for _ in 0..MAX_HEAD_EXPANSION_STEPS {
            id = resolver.resolve_ty(tys, id);
            let (key, _) = canonicalize_ty(tys, resolver, id, 8);
            if !seen.insert(key) {
                break;
            }
            match tys.get(id).clone() {
                TyKind::Alias { def_id, .. }
                    if self.stop_at_json_value && def_id == JSON_VALUE_DEF_ID =>
                {
                    break;
                }
                TyKind::Alias { def_id, args } => {
                    if let Some(info) = tys.alias_defs.get(&def_id).cloned() {
                        id = tys.substitute(info.target, &info.type_params, &args);
                    } else {
                        break;
                    }
                }
                TyKind::Opaque { def_id, args } => {
                    if let Some(scopes) = self.transparent_scopes
                        && let Some(info) = tys.opaque_defs.get(&def_id).cloned()
                        && scopes.contains(&info.owner)
                    {
                        id = tys.substitute(info.underlying, &info.type_params, &args);
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        resolver.resolve_ty(tys, id)
    }

    /// Convenience wrapper expanding with [`NoopResolver`].
    pub fn expand_static(&self, tys: &mut TyInterner, id: TyId) -> TyId {
        self.expand(tys, &NoopResolver, id)
    }
}

/// Return `Some(inner)` iff `ty` (already expanded to its head constructor) is the closed
/// standard `Option<inner>` = `[#Some(inner) | #None]`.
#[must_use]
pub fn extract_option_inner(tys: &TyInterner, interner: &Interner, ty: TyId) -> Option<TyId> {
    let TyKind::Variant(row) = tys.get(ty) else {
        return None;
    };
    if row.tail != RowTail::Closed || row.cases.len() != 2 {
        return None;
    }
    let some = interner.lookup("Some")?;
    let none = interner.lookup("None")?;
    if !matches!(row.cases.get(&none), Some(None)) {
        return None;
    }
    match row.cases.get(&some) {
        Some(Some(inner)) => Some(*inner),
        _ => None,
    }
}
