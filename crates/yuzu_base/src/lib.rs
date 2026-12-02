//! Shared foundational primitives for the Yuzu compiler.
//!
//! Leaf crate in the workspace dependency DAG with no internal crate dependencies
//! and zero global mutable state.

#![forbid(unsafe_code)]

pub mod collections;
pub mod file;
pub mod ice;
pub mod span;
pub mod symbol;

pub use collections::{FxBuildHasher, FxIndexMap, FxIndexSet, fx_index_map, fx_index_set};
pub use file::{FileId, LineCol, LineIndex, SourceFile};
pub use span::{Span, TextRange, TextSize};
pub use symbol::{Interner, Symbol};

/// Maximum magnitude of an IEEE 754 safe integer (`2^53 - 1`), defining the `Int` domain `[-MAX_SAFE_INT, MAX_SAFE_INT]`.
pub const MAX_SAFE_INT: i64 = 9_007_199_254_740_991;
