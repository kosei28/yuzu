//! Core High-Level IR (HIR) node definitions.

use la_arena::Arena;
use yuzu_base::{FileId, Symbol, TextRange};

use crate::id::{ExprId, ItemId, PatId, RowUseId, StmtId, TypeExprId};
use crate::source_map::HirSourceMap;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct SpannedSym {
    pub sym: Symbol,
    pub range: TextRange,
}

/// Occurrence of a row or effect row variable (`..R`, `..V`, `..E`) in a type, type argument, or effect clause.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct RowUse {
    pub name: Symbol,
    pub range: TextRange,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImportSource {
    pub specifier: String,
    pub range: TextRange,
}

#[derive(Clone, Debug)]
pub struct ModuleHir {
    pub file: FileId,
    pub root_items: Vec<ItemId>,
    pub root_stmts: Vec<StmtId>,
    pub items: Arena<Item>,
    pub exprs: Arena<Expr>,
    pub stmts: Arena<Stmt>,
    pub pats: Arena<Pat>,
    pub types: Arena<TypeExpr>,
    pub row_uses: Arena<RowUse>,
    pub source_map: HirSourceMap,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Visibility {
    Private,
    Public,
}

#[derive(Clone, Debug)]
pub struct Item {
    pub visibility: Visibility,
    pub docs: Vec<String>,
    pub kind: ItemKind,
}

#[derive(Clone, Debug)]
pub enum ItemKind {
    Mod(ModDecl),
    TypeAlias(TypeAliasDecl),
    OpaqueType(OpaqueTypeDecl),
    Const(ConstDecl),
    Use(UseDecl),
    ExternType(ExternTypeDecl),
    ExternBlock(ExternBlock),
    Fn(FnDecl),
}

#[derive(Clone, Debug)]
pub struct ModDecl {
    pub name: Option<Symbol>,
    pub items: Vec<ItemId>,
}

#[derive(Clone, Debug)]
pub struct TypeAliasDecl {
    pub name: Option<Symbol>,
    pub type_params: Vec<TypeParam>,
    pub ty: TypeExprId,
}

#[derive(Clone, Debug)]
pub struct OpaqueTypeDecl {
    pub name: Option<Symbol>,
    pub type_params: Vec<TypeParam>,
    pub underlying: TypeExprId,
}

#[derive(Clone, Debug)]
pub struct ConstDecl {
    pub name: Option<Symbol>,
    pub ty: TypeExprId,
    pub value: ExprId,
}

#[derive(Clone, Debug)]
pub struct UseDecl {
    pub from: Option<ImportSource>,
    pub bindings: Vec<ImportBinding>,
}

#[derive(Clone, Debug)]
pub struct ImportBinding {
    pub path: Vec<Symbol>,
    pub alias: Symbol,
    /// True for whole-file module binding (`from "./a.yuzu" use Foo [as Bar];`).
    pub is_namespace: bool,
    pub range: TextRange,
}

#[derive(Clone, Debug)]
pub struct ExternTypeDecl {
    pub name: Option<Symbol>,
    pub type_params: Vec<TypeParam>,
}

#[derive(Clone, Debug)]
pub struct ExternBlock {
    pub from: String,
    pub fns: Vec<ExternFnDecl>,
}

/// Shared function signature components for both regular and `extern` functions.
#[derive(Clone, Debug)]
pub struct FnSig {
    pub type_params: Vec<TypeParam>,
    pub params: Vec<Param>,
    pub ret_ty: TypeExprId,
    /// Explicit `! { ... }` effect clause (`Some(vec![])` for explicit `! {}`, `None` when omitted).
    pub effects: Option<Vec<EffectItem>>,
}

#[derive(Clone, Debug)]
pub struct ExternFnDecl {
    pub visibility: Visibility,
    pub is_async: bool,
    pub name: Option<Symbol>,
    pub sig: FnSig,
    pub range: TextRange,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum FnKind {
    Normal,
    Async,
    Comptime,
}

#[derive(Clone, Debug)]
pub struct FnDecl {
    pub kind: FnKind,
    pub name: Option<Symbol>,
    pub sig: FnSig,
    pub body: ExprId,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum TypeParamKind {
    Type,
    Row,
    ComptimeType,
}

#[derive(Clone, Debug)]
pub struct TypeParam {
    pub name: Symbol,
    pub kind: TypeParamKind,
    pub range: TextRange,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub is_comptime: bool,
    pub name: Option<Symbol>,
    pub ty: TypeExprId,
    pub range: TextRange,
}

#[derive(Clone, Debug)]
pub enum EffectItem {
    Ask(TypeExprId),
    Throw(TypeExprId),
    RowVar(RowUseId),
}

#[derive(Clone, Debug)]
pub enum TypeExpr {
    Path {
        segments: Vec<Symbol>,
        args: Vec<TypeArg>,
    },
    Unit,
    Tuple(Vec<TypeExprId>),
    Record {
        fields: Vec<(Symbol, TypeExprId)>,
        tail: Option<RowUseId>,
    },
    Variant {
        cases: Vec<(Symbol, Option<TypeExprId>)>,
        tail: Option<RowUseId>,
    },
    Fn {
        is_async: bool,
        params: Vec<TypeExprId>,
        ret: TypeExprId,
        effects: Vec<EffectItem>,
    },
    Error,
}

#[derive(Clone, Debug)]
pub enum TypeArg {
    Type(TypeExprId),
    RowVar(RowUseId),
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Let {
        is_mut: bool,
        pat: PatId,
        ty: Option<TypeExprId>,
        value: ExprId,
    },
    Const(ConstDecl),
    Assign {
        target: Symbol,
        target_range: TextRange,
        value: ExprId,
    },
    For {
        is_comptime: bool,
        pat: PatId,
        iter: ExprId,
        body: ExprId,
    },
    While {
        cond: ExprId,
        body: ExprId,
    },
    Return(Option<ExprId>),
    Break,
    Continue,
    Expr(ExprId),
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Not,
    Neg,
    Await,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Concat,
    Eq,
    Neq,
    Lt,
    LtEq,
    Gt,
    GtEq,
    And,
    Or,
}

#[derive(Clone, Debug)]
pub enum Literal {
    Unit,
    Bool(bool),
    Int(i64),
    Float(f64),
    BigInt(String),
    String(String),
}

#[derive(Clone, Debug)]
pub enum Expr {
    Literal(Literal),
    Path(Vec<Symbol>),
    Variant {
        tag: Symbol,
        payload: Option<ExprId>,
    },
    Record {
        spread: Option<ExprId>,
        fields: Vec<(Symbol, ExprId)>,
    },
    Array(Vec<ExprId>),
    Tuple(Vec<ExprId>),
    Unary {
        op: UnaryOp,
        expr: ExprId,
    },
    Binary {
        op: BinaryOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    Field {
        base: ExprId,
        field: Symbol,
    },
    Call {
        callee: ExprId,
        type_args: Vec<TypeArg>,
        args: Vec<ExprId>,
    },
    Block {
        stmts: Vec<StmtId>,
        tail: Option<ExprId>,
    },
    If {
        is_comptime: bool,
        cond: ExprId,
        then_branch: ExprId,
        else_branch: Option<ExprId>,
    },
    Match {
        scrutinee: ExprId,
        arms: Vec<MatchArm>,
    },
    Try {
        body: ExprId,
        catch_binder: Option<SpannedSym>,
        arms: Vec<MatchArm>,
    },
    PerformAsk,
    Provide {
        env: ExprId,
        body: ExprId,
    },
    Throw(ExprId),
    Closure {
        is_async: bool,
        params: Vec<ClosureParam>,
        ret_ty: Option<TypeExprId>,
        effects: Option<Vec<EffectItem>>,
        body: ExprId,
    },
    Missing,
}

#[derive(Clone, Debug)]
pub struct MatchArm {
    pub pat: PatId,
    pub guard: Option<ExprId>,
    pub body: ExprId,
    pub range: TextRange,
}

#[derive(Clone, Debug)]
pub struct ClosureParam {
    pub name: Option<Symbol>,
    pub ty: Option<TypeExprId>,
    pub range: TextRange,
}

#[derive(Clone, Debug)]
pub enum Pat {
    Wildcard,
    Literal(Literal),
    Ident(Symbol),
    Variant {
        tag: Symbol,
        payload: Option<PatId>,
    },
    Tuple(Vec<PatId>),
    Record {
        fields: Vec<(Symbol, PatId)>,
        has_rest: bool,
    },
    Or(Vec<PatId>),
    Error,
}
