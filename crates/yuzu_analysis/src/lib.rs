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
pub mod must_use;

pub use decision_tree::{AccessPath, DecisionTree, build_decision_tree};
pub use must_use::{check_must_use_module, check_must_use_project, contains_task};

use yuzu_base::Interner;
use yuzu_diagnostics::Diagnostic;
use yuzu_ty::{TirModule, TirProject, TyInterner};

/// Run all TIR static analyses (pattern exhaustiveness, unreachable arms, and Task Must-Use)
/// across a [`TirProject`].
#[must_use]
pub fn analyze_project(project: &TirProject, interner: &Interner) -> Vec<Diagnostic> {
    let mut diags = exhaustiveness::analyze_project(project, interner);
    diags.extend(must_use::check_must_use_project(project, interner));
    diags
}

/// Run all TIR static analyses on a single [`TirModule`].
#[must_use]
pub fn analyze_module(
    module: &TirModule,
    tys: &TyInterner,
    interner: &Interner,
) -> Vec<Diagnostic> {
    let mut diags = exhaustiveness::analyze_module(module, tys, interner);
    diags.extend(must_use::check_must_use_module(module, tys, interner));
    diags
}
