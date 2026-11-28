//! Deterministic hash-based collections backed by `IndexMap` + `FxHasher`.

use std::hash::BuildHasherDefault;

use indexmap::{IndexMap, IndexSet};
use rustc_hash::FxHasher;

/// Fast, deterministic hasher builder for compiler internal IDs and symbols.
pub type FxBuildHasher = BuildHasherDefault<FxHasher>;

/// Insertion-ordered map with deterministic iteration order and fast hashing.
pub type FxIndexMap<K, V> = IndexMap<K, V, FxBuildHasher>;

/// Insertion-ordered set with deterministic iteration order and fast hashing.
pub type FxIndexSet<T> = IndexSet<T, FxBuildHasher>;

/// Construct an empty [`FxIndexMap`].
#[must_use]
pub fn fx_index_map<K, V>() -> FxIndexMap<K, V> {
    IndexMap::with_hasher(FxBuildHasher::default())
}

/// Construct an empty [`FxIndexSet`].
#[must_use]
pub fn fx_index_set<T>() -> FxIndexSet<T> {
    IndexSet::with_hasher(FxBuildHasher::default())
}

#[cfg(test)]
mod tests {
    use super::{fx_index_map, fx_index_set};

    #[test]
    fn preserves_insertion_order() {
        let mut map = fx_index_map();
        map.insert("beta", 2);
        map.insert("alpha", 1);
        map.insert("gamma", 3);

        let keys: Vec<&str> = map.keys().copied().collect();
        assert_eq!(keys, vec!["beta", "alpha", "gamma"]);

        let mut set = fx_index_set();
        set.insert(30);
        set.insert(10);
        set.insert(20);
        let items: Vec<i32> = set.into_iter().collect();
        assert_eq!(items, vec![30, 10, 20]);
    }
}
