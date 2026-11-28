//! Typed Intermediate Representation (TIR) consumed by analysis and JS codegen.

use yuzu_base::{FileId, FxIndexMap, Span, Symbol};
use yuzu_diagnostics::Diagnostic;
use yuzu_hir::{Literal, Visibility};
use yuzu_resolve::{DefId, LocalId, ScopeOwner, StdBuiltinFn};

use crate::ty::{TyId, TyInterner};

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
    pub reexports: Vec<TirReexport>,
}

#[derive(Clone, Debug)]
pub enum TirItem {
    Mod(TirMod),
    Fn(TirFn),
    Const(TirConst),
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
    pub ty: TyId,
    pub value: TirExpr,
}

#[derive(Clone, Debug)]
pub struct TirFn {
    pub def_id: DefId,
    pub name: Symbol,
    pub visibility: Visibility,
    pub is_async: bool,
    pub params: Vec<(LocalId, Symbol, TyId)>,
    pub ret_ty: TyId,
    pub body: TirExpr,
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
    Closure {
        is_async: bool,
        params: Vec<(LocalId, Symbol, TyId)>,
        body: Box<TirExpr>,
    },
    Error,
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
