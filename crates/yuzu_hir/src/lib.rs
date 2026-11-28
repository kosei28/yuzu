//! Arena-allocated High-Level IR (HIR) and AST-to-HIR lowering for Yuzu.
//!
//! # Preconditions
//! - Depends only on `yuzu_base`, `yuzu_diagnostics`, `yuzu_syntax`, and `la-arena`.
//! - Never depends on `rowan` directly; reads CST strictly via `yuzu_syntax::ast`.
//!
//! # Postconditions
//! - Syntactic sugar (`|>`, record field shorthand, implicit `-> Unit`, nested `use` trees)
//!   is lowered into clean arena-indexed HIR nodes with full `HirSourceMap` back-mappings.
//! - String escapes and `Int` safe-integer literal bounds (`±(2^53 - 1)`) are validated here.

#![forbid(unsafe_code)]

pub mod hir;
pub mod id;
pub mod lower;
pub mod source_map;

pub use hir::*;
pub use id::*;
pub use lower::{LowerOutput, lower_file};
pub use source_map::{ExprOrigin, HirSourceMap};
