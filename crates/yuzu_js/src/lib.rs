//! Structured JavaScript AST, hygiene escaping, decision-tree lowering, and readable ESM printer.
//!
//! # Preconditions
//! - Depends only on `yuzu_base`, `yuzu_diagnostics`, `yuzu_hir`, `yuzu_ty`, `yuzu_analysis`,
//!   and `yuzu_std`.
//!
//! # Postconditions
//! - Never emits raw string concatenation of user expressions; all output passes through [`JsModule`].
//! - Escapes all JS reserved words and disambiguates local variable shadowing deterministically.

#![forbid(unsafe_code)]

pub mod ast;
pub mod extern_abi;
pub mod hygiene;
pub mod lower;
pub mod printer;

pub use ast::{JsExpr, JsImport, JsImportKind, JsModule, JsStmt};
pub use extern_abi::extern_returns_task;
pub use hygiene::{HygieneScope, is_js_reserved, sanitize_ident};
pub use lower::{
    EmitContext, EmitOutput, ExternalDefAccess, emit_module, emit_module_with_context,
};
pub use printer::print_module;
