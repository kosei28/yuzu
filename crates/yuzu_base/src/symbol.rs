//! Zero-global-state string interner producing compact `Copy` [`Symbol`] IDs.

use serde::{Deserialize, Serialize};

use crate::{FxIndexSet, fx_index_set, ice};

/// Compact, `Copy` handle representing an interned identifier, field label, or variant tag.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Symbol(u32);

impl Symbol {
    /// Return the underlying raw index.
    #[must_use]
    pub const fn raw(self) -> u32 {
        self.0
    }
}

/// Deterministic, instance-scoped string interner with no global mutable state.
#[derive(Clone, Debug, Default)]
pub struct Interner {
    entries: FxIndexSet<Box<str>>,
}

impl Interner {
    /// Create a new empty [`Interner`].
    #[must_use]
    pub fn new() -> Self {
        Self {
            entries: fx_index_set(),
        }
    }

    /// Intern `text` and return its unique [`Symbol`].
    pub fn intern(&mut self, text: &str) -> Symbol {
        if let Some(idx) = self.entries.get_index_of(text) {
            return Symbol(u32::try_from(idx).unwrap_or_else(|_| {
                ice!("symbol interner exceeded u32::MAX entries");
            }));
        }
        let (idx, _) = self.entries.insert_full(Box::from(text));
        Symbol(u32::try_from(idx).unwrap_or_else(|_| {
            ice!("symbol interner exceeded u32::MAX entries");
        }))
    }

    /// Look up `text` without inserting it.
    #[must_use]
    pub fn lookup(&self, text: &str) -> Option<Symbol> {
        let idx = self.entries.get_index_of(text)?;
        Some(Symbol(u32::try_from(idx).unwrap_or_else(|_| {
            ice!("symbol interner exceeded u32::MAX entries");
        })))
    }

    /// Resolve a [`Symbol`] back to its `&str` slice.
    #[must_use]
    pub fn resolve(&self, symbol: Symbol) -> &str {
        self.entries
            .get_index(symbol.0 as usize)
            .map(Box::as_ref)
            .unwrap_or_else(|| ice!("invalid Symbol({:?}) for this Interner", symbol))
    }

    /// Total number of interned symbols.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Return `true` if no symbols have been interned.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn intern_and_resolve_round_trip() {
        let mut interner = Interner::new();
        assert!(interner.is_empty());

        let s1 = interner.intern("email");
        let s2 = interner.intern("payment");
        let s3 = interner.intern("email");

        assert_eq!(s1, s3);
        assert_ne!(s1, s2);
        assert_eq!(interner.len(), 2);
        assert_eq!(interner.resolve(s1), "email");
        assert_eq!(interner.resolve(s2), "payment");
        assert_eq!(interner.lookup("email"), Some(s1));
        assert_eq!(interner.lookup("missing"), None);
    }
}
