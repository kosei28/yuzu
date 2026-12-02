//! Structured JavaScript AST, hygiene escaping, decision-tree lowering, multi-file ESM linking,
//! embedded `_std/*.mjs` runtime assets, and readable ESM printer.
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
mod imports;
pub mod link;
pub mod lower;
pub mod naming;
pub mod printer;
pub mod runtime_assets;

pub use ast::{JsExpr, JsImport, JsImportKind, JsModule, JsStmt};
pub use extern_abi::{extern_returns_task, fn_returns_task};
pub use hygiene::{HygieneScope, is_js_reserved, sanitize_ident};
pub use link::{ProjectLinkPlan, plan_project_links, relative_posix_path};
pub use lower::{
    EmitContext, EmitOutput, ExternalDefAccess, emit_module, emit_module_with_context,
};
pub use naming::{
    STD_OUT_DIR_NAME, async_internal_export_name, is_dual_exported_extern, is_dual_exported_fn,
    private_export_name,
};
pub use printer::print_module;
pub use runtime_assets::{ASYNC_MJS, CORE_MJS, JSON_BRIDGE_MJS, RUNTIME_MJS, runtime_source};
