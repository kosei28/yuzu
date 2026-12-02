//! Typed Intermediate Representation (TIR) consumed by analysis and JS codegen.

pub mod builder;
pub mod visit;

use yuzu_base::{FileId, FxIndexMap, Span, Symbol};
use yuzu_diagnostics::Diagnostic;
use yuzu_hir::{Literal, Visibility};
use yuzu_resolve::{DefId, LocalId, ScopeOwner, StdBuiltinFn};

use crate::ty::{EffectAbi, EffectRow, TyId, TyInterner};

pub use builder::TirBuilder;
pub use visit::{
    TirMutVisitor, TirVisitor, walk_expr, walk_expr_mut, walk_fn, walk_fn_mut, walk_item,
    walk_item_mut, walk_match_arm, walk_match_arm_mut, walk_pat, walk_pat_mut, walk_stmt,
    walk_stmt_mut,
};

/// Public value/module re-export (`pub use ...` or `pub from "..." use ...`).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct TirReexport {
    pub owner: ScopeOwner,
    pub target: DefId,
    pub alias: Symbol,
    pub from_file: Option<FileId>,
    pub is_namespace: bool,
}

/// Complete typed project across one or more files.
#[derive(Clone, Debug)]
pub struct TirProject {
    pub order: Vec<FileId>,
    pub tys: TyInterner,
    pub modules: FxIndexMap<FileId, TirModule>,
    pub diagnostics: Vec<Diagnostic>,
}

/// Fully typed module ready for static analysis and JS lowering.
#[derive(Clone, Debug)]
pub struct TirModule {
    pub file: FileId,
    pub items: Vec<TirItem>,
    /// File-root executable statements run in source order after module declarations initialize.
    pub top_level_stmts: Vec<TirStmt>,
    /// Erased `comptime fn` bodies retained solely for static analysis (e.g. `match` exhaustiveness).
    pub comptime_fns: Vec<TirFn>,
    pub reexports: Vec<TirReexport>,
    /// Final normalized types of all local variables & parameters in this module (used by `yuzu_analysis`).
    pub local_tys: FxIndexMap<LocalId, TyId>,
}

#[derive(Clone, Debug)]
pub enum TirItem {
    Mod(TirMod),
    Fn(TirFn),
    Const(TirConst),
    ExternBlock(TirExternBlock),
}

#[derive(Clone, Debug)]
pub struct TirExternBlock {
    pub from: String,
    pub fns: Vec<TirExternFn>,
}

#[derive(Clone, Debug)]
pub struct TirExternFn {
    pub def_id: DefId,
    pub name: Symbol,
    pub visibility: Visibility,
    pub is_async: bool,
    pub abi: EffectAbi,
    pub params: Vec<TyId>,
    pub ret_ty: TyId,
    pub effects: EffectRow,
    /// Transparent scopes active at the `extern` declaration site for opaque-type unwrapping.
    pub transparent_scopes: Vec<ScopeOwner>,
}

#[derive(Clone, Debug)]
pub struct TirMod {
    pub def_id: DefId,
    pub name: Symbol,
    pub visibility: Visibility,
    pub items: Vec<TirItem>,
}

#[derive(Clone, Debug)]
pub struct TirConst {
    pub def_id: DefId,
    pub name: Symbol,
    pub visibility: Visibility,
    pub span: Span,
    pub ty: TyId,
    pub value: TirExpr,
}

#[derive(Clone, Debug)]
pub struct TirFn {
    pub def_id: DefId,
    pub name: Symbol,
    pub visibility: Visibility,
    pub is_async: bool,
    pub abi: EffectAbi,
    pub params: Vec<(LocalId, Symbol, TyId)>,
    pub ret_ty: TyId,
    pub body: TirExpr,
    /// Defining/call-site transparent scopes for opaque-type unwrapping during analysis.
    /// Empty for lexically placed functions (which inherit scopes from enclosing `TirItem::Mod`),
    /// and populated for comptime-specialized functions emitted at file root.
    pub transparent_scopes: Vec<ScopeOwner>,
}

/// Typed unary operator (overload already resolved).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum ResolvedUnaryOp {
    BoolNot,
    IntNeg,
    FloatNeg,
    BigIntNeg,
}

/// Typed binary operator (overload already resolved for JS emission).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum ResolvedBinOp {
    IntAdd,
    IntSub,
    IntMul,
    IntDiv,
    FloatAdd,
    FloatSub,
    FloatMul,
    FloatDiv,
    BigIntAdd,
    BigIntSub,
    BigIntMul,
    StrConcat,
    ArrayConcat,
    PrimEq,
    PrimNeq,
    StructEq,
    StructNeq,
    Lt,
    LtEq,
    Gt,
    GtEq,
    BoolAnd,
    BoolOr,
}

#[derive(Clone, Debug)]
pub struct TirMatchArm {
    pub pat: TirPat,
    pub guard: Option<TirExpr>,
    pub body: TirExpr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct TirExpr {
    pub ty: TyId,
    pub span: Span,
    pub kind: TirExprKind,
}

#[derive(Clone, Debug)]
pub enum TirExprKind {
    Literal(Literal),
    Local(LocalId),
    DefRef(DefId),
    StdBuiltin(StdBuiltinFn),
    Variant {
        tag: Symbol,
        payload: Option<Box<TirExpr>>,
    },
    Record {
        spread: Option<Box<TirExpr>>,
        fields: Vec<(Symbol, TirExpr)>,
    },
    Array(Vec<TirExpr>),
    Tuple(Vec<TirExpr>),
    Unary {
        op: ResolvedUnaryOp,
        expr: Box<TirExpr>,
    },
    Binary {
        op: ResolvedBinOp,
        lhs: Box<TirExpr>,
        rhs: Box<TirExpr>,
    },
    Field {
        base: Box<TirExpr>,
        field: Symbol,
    },
    Call {
        callee: Box<TirExpr>,
        callee_abi: EffectAbi,
        is_async_call: bool,
        /// `true` when directly wrapped in `await f(...)` so the fallback `$yuzuSpawn` guard can be omitted.
        immediate_await: bool,
        args: Vec<TirExpr>,
    },
    Block {
        stmts: Vec<TirStmt>,
        tail: Option<Box<TirExpr>>,
    },
    If {
        cond: Box<TirExpr>,
        then_branch: Box<TirExpr>,
        else_branch: Option<Box<TirExpr>>,
    },
    Match {
        scrutinee: Box<TirExpr>,
        scrutinee_ty: TyId,
        arms: Vec<TirMatchArm>,
    },
    Try {
        body: Box<TirExpr>,
        catch_binder: Option<(LocalId, Symbol)>,
        scrutinee_ty: TyId,
        arms: Vec<TirMatchArm>,
        caught_all: bool,
    },
    PerformAsk,
    Provide {
        env: Box<TirExpr>,
        body: Box<TirExpr>,
        has_outer_ctx: bool,
    },
    Throw(Box<TirExpr>),
    Await(Box<TirExpr>),
    /// General Effect ABI adapter between `Pure` and `WithCtx` calling conventions,
    /// including higher-order callback parameters and returned function values.
    EffectAdapt {
        inner: Box<TirExpr>,
        is_async: bool,
        outer_abi: EffectAbi,
        inner_abi: EffectAbi,
        param_adapts: Vec<FnParamAdapt>,
        ret_adapt: Option<Box<FnReturnAdapt>>,
    },
    Closure {
        is_async: bool,
        abi: EffectAbi,
        params: Vec<(LocalId, Symbol, TyId)>,
        body: Box<TirExpr>,
    },
    Error,
}

/// Per-parameter ABI adaptation performed inside [`TirExprKind::EffectAdapt`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FnParamAdapt {
    /// Forward argument unchanged.
    Pass,
    /// Adapt a function argument from `outer_abi` to `inner_abi`.
    AdaptFn {
        outer_abi: EffectAbi,
        inner_abi: EffectAbi,
        param_count: usize,
    },
}

/// Return-value ABI adaptation performed inside [`TirExprKind::EffectAdapt`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnReturnAdapt {
    pub outer_abi: EffectAbi,
    pub inner_abi: EffectAbi,
    pub param_count: usize,
}

#[derive(Clone, Debug)]
pub enum TirStmt {
    Let {
        is_mut: bool,
        pat: TirPat,
        value: TirExpr,
    },
    Assign {
        target: LocalId,
        value: TirExpr,
    },
    For {
        pat: TirPat,
        iter: TirExpr,
        body: TirExpr,
    },
    While {
        cond: TirExpr,
        body: TirExpr,
    },
    Return(Option<TirExpr>),
    Throw(TirExpr),
    Break,
    Continue,
    Expr(TirExpr),
}

#[derive(Clone, Debug)]
pub enum TirPat {
    Wildcard,
    Literal(Literal),
    Ident(LocalId, Symbol),
    Variant {
        tag: Symbol,
        payload: Option<Box<TirPat>>,
    },
    Tuple(Vec<TirPat>),
    Record {
        fields: Vec<(Symbol, TirPat)>,
        has_rest: bool,
    },
    Or(Vec<TirPat>),
}
