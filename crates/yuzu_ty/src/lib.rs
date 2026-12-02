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

mod abi;
pub mod comptime_api;
pub mod const_order;
pub mod infer;
mod json_spec;
pub mod tir;
pub mod ty;
pub mod unify;

pub use comptime_api::{
    ComptimeEngine, ComptimeEnv, ComptimeHost, ComptimeValue, FuelBudget, NoopComptimeEngine,
    SpecializeKey, SpecializeReserve, SpecializedFnInfo,
};
pub use const_order::{ModuleConstOrder, analyze_module_consts};
pub use infer::{
    CheckOutput, check_module, check_module_with_comptime, check_project,
    check_project_with_comptime,
};
pub use tir::*;
pub use ty::{
    AliasDefInfo, CanonArg, CanonRecordRow, CanonTy, CanonVariantRow, EffVarId, EffectAbi,
    EffectRow, EffectTail, GenericArg, HeadExpander, JSON_VALUE_DEF_ID, NoopResolver,
    NormalizeFolder, OpaqueDefInfo, RecordRow, RowKind, RowTail, RowVarId, TyFolder, TyId,
    TyInterner, TyKind, TyResolver, TyVarId, TyVisitor, TypeSubstituter, VariantRow,
    extract_option_inner,
};
pub use unify::{RowLacksConflict, UnifyCtx, UnifyTable, VarSnapshot};
pub use yuzu_resolve::{
    DefId, LocalId, ScopeOwner, StdBuiltinFn, StdBuiltinType, StdModule, StdRuntimeFile,
    TypeParamId,
};
