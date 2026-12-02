//! Unified module-scope binding table unifying user definitions and imported `std:*` items.

use yuzu_base::{FxIndexMap, Span, Symbol, fx_index_map};
use yuzu_hir::Visibility;
use yuzu_std::{StdBuiltinFn, StdBuiltinType, StdModule};

use crate::def::{DefId, DefKind, ModMember, ModMembersMap, ScopeOwner};

/// What a single symbol in a module scope resolves to.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(crate) enum ScopeTarget {
    Def(DefKind, DefId),
    StdMod(StdModule),
    StdType(StdBuiltinType),
    StdFn(StdBuiltinFn),
}

/// Entry stored inside a module's lexical scope table.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(crate) struct ScopeEntry {
    pub(crate) target: ScopeTarget,
    pub(crate) visibility: Visibility,
    pub(crate) span: Span,
}

/// Single authoritative table for all module-level bindings (`Def`s and imported `std:*` items),
/// keyed by enclosing [`ScopeOwner`].
#[derive(Clone, Debug, Default)]
pub(crate) struct ScopeTable {
    scopes: FxIndexMap<ScopeOwner, FxIndexMap<Symbol, ScopeEntry>>,
}

impl ScopeTable {
    pub(crate) fn ensure_scope(&mut self, owner: ScopeOwner) {
        self.scopes.entry(owner).or_insert_with(fx_index_map);
    }

    /// Insert a binding into `owner`, returning `Err(prev_span)` if `name` is already bound there.
    pub(crate) fn insert(
        &mut self,
        owner: ScopeOwner,
        name: Symbol,
        entry: ScopeEntry,
    ) -> Result<(), Span> {
        let members = self.scopes.entry(owner).or_insert_with(fx_index_map);
        if let Some(prev) = members.get(&name) {
            return Err(prev.span);
        }
        members.insert(name, entry);
        Ok(())
    }

    #[must_use]
    pub(crate) fn get(&self, owner: ScopeOwner, name: Symbol) -> Option<ScopeEntry> {
        self.scopes
            .get(&owner)
            .and_then(|members| members.get(&name).copied())
    }

    /// Search an enclosing lexical module stack from innermost to outermost.
    #[must_use]
    pub(crate) fn lookup_lexical(&self, stack: &[ScopeOwner], name: Symbol) -> Option<ScopeEntry> {
        for &owner in stack.iter().rev() {
            if let Some(entry) = self.get(owner, name) {
                return Some(entry);
            }
        }
        None
    }

    /// Extract user-defined [`ModMember`] entries for downstream crates (`yuzu_ty`, `yuzu_driver`).
    #[must_use]
    pub(crate) fn to_mod_members(&self) -> ModMembersMap {
        let mut out = fx_index_map();
        for (&owner, entries) in &self.scopes {
            let mut members = fx_index_map();
            for (&sym, &entry) in entries {
                if let ScopeTarget::Def(kind, def_id) = entry.target {
                    members.insert(
                        sym,
                        ModMember {
                            kind,
                            def_id,
                            visibility: entry.visibility,
                            span: entry.span,
                        },
                    );
                }
            }
            out.insert(owner, members);
        }
        out
    }
}
