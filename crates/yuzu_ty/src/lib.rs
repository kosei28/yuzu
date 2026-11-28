//! Static type system, unification, deferred operator resolution, and Typed IR (TIR).
//!
//! # Preconditions
//! - Depends only on `yuzu_base`, `yuzu_diagnostics`, `yuzu_hir`, `yuzu_resolve`, and `la-arena`.
//!
//! # Postconditions
//! - Every TIR expression carries a resolved [`TyId`] (no unresolved inference variables remain
//!   when no error diagnostics are emitted).
//! - All overloaded operators (`+`, `-`, `*`, `<`, `++`, `==`) are resolved to explicit typed ops.

#![forbid(unsafe_code)]

pub mod infer;
pub mod tir;
pub mod ty;
pub mod unify;

pub use infer::{CheckOutput, check_module};
pub use tir::*;
pub use ty::{
    EffectRow, EffectTail, RecordRow, RowTail, TyId, TyInterner, TyKind, TyVarId, VariantRow,
};
pub use yuzu_resolve::{DefId, LocalId, StdBuiltinFn};
