//! Static type checking, Rémy row unification with Lacks, polymorphic variants, opaque types,
//! guarded recursive type aliases, and Typed IR (TIR).
//!
//! # Preconditions
//! - Depends only on `yuzu_base`, `yuzu_diagnostics`, `yuzu_hir`, `yuzu_resolve`, and `la-arena`.
//!
//! # Postconditions
//! - Emits a complete [`TirProject`] / [`TirModule`] with resolved operators, normalized row
//!   types, and structured `E03xx` diagnostics on violations.

#![forbid(unsafe_code)]

pub mod infer;
pub mod tir;
pub mod ty;
pub mod unify;

pub use infer::{CheckOutput, check_module, check_project};
pub use tir::*;
pub use ty::{
    AliasDefInfo, CanonArg, CanonTy, EffVarId, EffectAbi, EffectRow, EffectTail, GenericArg,
    OpaqueDefInfo, RecordRow, RowKind, RowTail, RowVarId, TyId, TyInterner, TyKind, TyVarId,
    VariantRow,
};
pub use unify::{UnifyCtx, UnifyTable};
pub use yuzu_resolve::{
    DefId, LocalId, ScopeOwner, StdBuiltinFn, StdBuiltinType, StdModule, StdRuntimeFile,
    TypeParamId,
};
