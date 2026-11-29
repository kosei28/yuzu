//! Minimal ES Module JavaScript AST for safe, readable code generation.

/// Complete ES Module output unit.
#[derive(Clone, Debug)]
pub struct JsModule {
    pub imports: Vec<JsImport>,
    pub stmts: Vec<JsStmt>,
}

/// Kind of ES Module import declaration.
#[derive(Clone, Debug)]
pub enum JsImportKind {
    /// `import { orig as local, ... } from "...";`
    Named(Vec<(String, String)>),
    /// `import * as alias from "...";`
    Namespace(String),
}

#[derive(Clone, Debug)]
pub struct JsImport {
    pub kind: JsImportKind,
    pub from: String,
}

#[derive(Clone, Debug)]
pub enum JsStmt {
    FnDecl {
        is_export: bool,
        is_async: bool,
        name: String,
        params: Vec<String>,
        body: Vec<JsStmt>,
    },
    VarDecl {
        is_export: bool,
        is_const: bool,
        pat: JsPat,
        init: Option<JsExpr>,
    },
    Assign {
        target: String,
        value: JsExpr,
    },
    AssignProp {
        object: String,
        property: String,
        value: JsExpr,
    },
    If {
        cond: JsExpr,
        then_body: Vec<JsStmt>,
        else_body: Option<Vec<JsStmt>>,
    },
    Switch {
        discr: JsExpr,
        /// `None` = `default:`, `Some(expr)` = `case <expr>:`
        cases: Vec<(Option<JsExpr>, Vec<JsStmt>)>,
    },
    Block(Vec<JsStmt>),
    While {
        label: Option<String>,
        cond: JsExpr,
        body: Vec<JsStmt>,
    },
    ForOf {
        label: Option<String>,
        pat: JsPat,
        iter: JsExpr,
        body: Vec<JsStmt>,
    },
    TryCatch {
        try_body: Vec<JsStmt>,
        catch_param: String,
        catch_body: Vec<JsStmt>,
    },
    Throw(JsExpr),
    Return(Option<JsExpr>),
    Break(Option<String>),
    Continue(Option<String>),
    Expr(JsExpr),
    ExportAlias {
        local: String,
        exported: String,
    },
}

#[derive(Clone, Debug)]
pub enum JsPat {
    Ident(String),
    Array(Vec<JsPat>),
    Object(Vec<(String, JsPat)>),
}

#[derive(Clone, Debug)]
pub enum JsExpr {
    Undefined,
    Bool(bool),
    Number(String),
    BigInt(String),
    String(String),
    Ident(String),
    Array(Vec<JsArrayElem>),
    Object(Vec<JsObjProp>),
    Member {
        object: Box<JsExpr>,
        property: String,
    },
    Index {
        object: Box<JsExpr>,
        index: Box<JsExpr>,
    },
    Call {
        callee: Box<JsExpr>,
        args: Vec<JsExpr>,
    },
    Unary {
        op: &'static str,
        expr: Box<JsExpr>,
    },
    Await(Box<JsExpr>),
    Binary {
        op: &'static str,
        lhs: Box<JsExpr>,
        rhs: Box<JsExpr>,
    },
    Arrow {
        is_async: bool,
        params: Vec<String>,
        body: Vec<JsStmt>,
    },
}

#[derive(Clone, Debug)]
pub enum JsArrayElem {
    Expr(JsExpr),
    Spread(JsExpr),
}

#[derive(Clone, Debug)]
pub enum JsObjProp {
    Spread(JsExpr),
    KeyValue(String, JsExpr),
}
