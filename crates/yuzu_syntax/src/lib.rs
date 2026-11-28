//! Hand-written lexer, event-based Pratt parser, and `rowan`-backed Lossless CST for Yuzu.
//!
//! # Preconditions
//! - Depends only on `yuzu_base`, `yuzu_diagnostics`, and `rowan`.
//! - Encapsulates `rowan` completely; downstream crates interact through the CST/AST facade here.
//!
//! # Postconditions
//! - Never panics on any UTF-8 input.
//! - Lossless invariant: `parse(file_id, src).syntax().text() == src` always holds.

#![forbid(unsafe_code)]

pub mod ast;
pub mod lexer;
pub mod parser;
pub mod syntax_kind;

pub use parser::{Parse, parse};
pub use syntax_kind::{SyntaxElement, SyntaxKind, SyntaxNode, SyntaxToken, YuzuLanguage};
