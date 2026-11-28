//! Static analyses on TIR: Maranget pattern exhaustiveness (`E0410`), unreachable arm
//! detection (`W0410`), and pattern decision tree compilation for JS codegen.
//!
//! # Preconditions
//! - Depends only on `yuzu_base`, `yuzu_diagnostics`, `yuzu_hir`, and `yuzu_ty`.
//!
//! # Postconditions
//! - Reports non-exhaustive `match` expressions with concrete counterexample witnesses (`E0410`)
//!   and unreachable arms (`W0410`).
//! - Produces deterministic [`DecisionTree`] structures consumed by `yuzu_js`.

#![forbid(unsafe_code)]

pub mod decision_tree;
pub mod exhaustiveness;

pub use decision_tree::{AccessPath, DecisionTree, build_decision_tree};
pub use exhaustiveness::{analyze_module, analyze_project};
