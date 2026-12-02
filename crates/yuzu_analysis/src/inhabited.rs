//! Least-fixed-point type inhabitedness analysis respecting opaque transparency scopes.

use yuzu_base::{FxIndexSet, fx_index_set};
use yuzu_ty::{CanonTy, RowTail, ScopeOwner, TyId, TyInterner, TyKind};

const MAX_INHABITED_DEPTH: u32 = 64;

/// Return `false` for `Never`, `Error`, empty closed variants, and purely cyclic recursive types
/// with no inhabited base case (e.g. `type Empty = [#Wrap(Empty)]`).
#[must_use]
pub(crate) fn is_inhabited(
    tys: &mut TyInterner,
    transparent_scopes: &FxIndexSet<ScopeOwner>,
    ty: TyId,
) -> bool {
    let mut visiting = fx_index_set();
    is_inhabited_inner(tys, transparent_scopes, ty, &mut visiting, 0)
}

fn is_inhabited_inner(
    tys: &mut TyInterner,
    transparent_scopes: &FxIndexSet<ScopeOwner>,
    ty: TyId,
    visiting: &mut FxIndexSet<CanonTy>,
    depth: u32,
) -> bool {
    if depth >= MAX_INHABITED_DEPTH {
        return true;
    }
    // Structural `Arena<TyKind>` nodes are acyclic; cycles can only pass through `TyKind::Alias`
    // or transparent `TyKind::Opaque`. Never treat a depth-capped canonical key as a cycle so
    // deeply nested non-recursive types are not falsely classified as uninhabited.
    match tys.get(ty).clone() {
        TyKind::Alias { def_id, args } => {
            let Some(info) = tys.alias_defs.get(&def_id).cloned() else {
                return true;
            };
            let key = tys.canonical_key(ty, 16);
            let track_cycle = !key.has_depth_cap();
            if track_cycle && !visiting.insert(key.clone()) {
                return false;
            }
            let expanded = tys.substitute(info.target, &info.type_params, &args);
            let res = is_inhabited_inner(tys, transparent_scopes, expanded, visiting, depth + 1);
            if track_cycle {
                visiting.shift_remove(&key);
            }
            res
        }
        TyKind::Opaque { def_id, args } => {
            let Some(info) = tys.opaque_defs.get(&def_id).cloned() else {
                return true;
            };
            if !transparent_scopes.contains(&info.owner) {
                return true;
            }
            let key = tys.canonical_key(ty, 16);
            let track_cycle = !key.has_depth_cap();
            if track_cycle && !visiting.insert(key.clone()) {
                return false;
            }
            let expanded = tys.substitute(info.underlying, &info.type_params, &args);
            let res = is_inhabited_inner(tys, transparent_scopes, expanded, visiting, depth + 1);
            if track_cycle {
                visiting.shift_remove(&key);
            }
            res
        }
        TyKind::Never | TyKind::Error => false,
        TyKind::Tuple(elems) => elems
            .into_iter()
            .all(|e| is_inhabited_inner(tys, transparent_scopes, e, visiting, depth + 1)),
        TyKind::Record(rec_row) => rec_row
            .fields
            .values()
            .all(|&f| is_inhabited_inner(tys, transparent_scopes, f, visiting, depth + 1)),
        TyKind::Variant(vrow) => {
            if vrow.tail != RowTail::Closed {
                true
            } else {
                vrow.cases.values().any(|opt_pty| match opt_pty {
                    None => true,
                    Some(pty) => {
                        is_inhabited_inner(tys, transparent_scopes, *pty, visiting, depth + 1)
                    }
                })
            }
        }
        _ => true,
    }
}
