//! Structured ES Module JS AST, identifier hygiene, Destination-Driven lowering, and pretty printer.
//!
//! # Preconditions
//! - Depends only on `yuzu_base`, `yuzu_diagnostics`, `yuzu_hir`, `yuzu_ty`, and `yuzu_std`.
//! - Consumes verified [`yuzu_ty::TirModule`] with resolved operator kinds.
//!
//! # Postconditions
//! - Emits human-readable, syntactically valid ES Module (`.mjs`) code with zero JS keyword
//!   collisions and minimal on-demand runtime imports (`_std/runtime.mjs`, `_std/core.mjs`).

#![forbid(unsafe_code)]

pub mod ast;
pub mod hygiene;
pub mod lower;
pub mod printer;

pub use lower::{EmitOutput, emit_module};
