//! Shared foundational primitives for the Yuzu compiler.
//!
//! # Preconditions
//! - Leaf crate in the Yuzu workspace dependency DAG; has no internal crate dependencies.
//!
//! # Postconditions
//! - Provides deterministic collections (`FxIndexMap`, `FxIndexSet`), source file/line indexing,
//!   lightweight `Copy` identifiers (`FileId`, `Symbol`, `Span`), and structured ICE reporting.
//! - Zero global mutable state, guaranteeing deterministic parallel compilation and testing.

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
