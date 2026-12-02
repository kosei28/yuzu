//! Static analyses on TIR: Maranget pattern exhaustiveness (`E0410`), unreachable arm
//! detection (`W0410`), eager module `const` cycle/order analysis (`E0501`), and pattern
//! decision tree compilation for JS codegen.
//!
//! # Preconditions
//! - Depends only on `yuzu_base`, `yuzu_diagnostics`, `yuzu_hir`, and `yuzu_ty`.
//!
//! # Postconditions
//! - Reports non-exhaustive `match` expressions with concrete counterexample witnesses (`E0410`),
//!   unreachable arms (`W0410`), and cyclic module `const` initializers (`E0501`).
//! - Produces deterministic [`DecisionTree`] and [`ModuleConstOrder`] structures consumed by `yuzu_js`.

#![forbid(unsafe_code)]

pub mod const_order;
pub mod decision_tree;
pub mod exhaustiveness;
mod inhabited;

pub use const_order::{ModuleConstOrder, analyze_module_consts};
pub use decision_tree::{AccessPath, DecisionTree, build_decision_tree};

use yuzu_base::Interner;
use yuzu_diagnostics::Diagnostic;
use yuzu_ty::{TirModule, TirProject, TyInterner};

/// Run all TIR static analyses (pattern exhaustiveness, unreachable arms, and `const` cycle
/// detection) across a [`TirProject`] without cloning [`TyInterner`].
#[must_use]
pub fn analyze_project(project: &mut TirProject, interner: &Interner) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    exhaustiveness::analyze_project_exhaustiveness(project, interner, &mut diagnostics);
    for &file_id in &project.order {
        if let Some(module) = project.modules.get(&file_id) {
            const_order::check_module_const_cycles(module, interner, &mut diagnostics);
        }
    }
    diagnostics
}

/// Run all TIR static analyses on a single [`TirModule`] without cloning [`TyInterner`].
#[must_use]
pub fn analyze_module(
    module: &TirModule,
    tys: &mut TyInterner,
    interner: &Interner,
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    exhaustiveness::analyze_module_exhaustiveness(module, tys, interner, &mut diagnostics);
    const_order::check_module_const_cycles(module, interner, &mut diagnostics);
    diagnostics
}
