//! Minimal ES Module JavaScript AST for safe, readable code generation.

/// Complete ES Module output unit.
#[derive(Clone, Debug)]
pub struct JsModule {
    pub imports: Vec<JsImport>,
    pub stmts: Vec<JsStmt>,
}

#[derive(Clone, Debug)]
pub struct JsImport {
    pub specifiers: Vec<String>,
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
    If {
        cond: JsExpr,
        then_body: Vec<JsStmt>,
        else_body: Option<Vec<JsStmt>>,
    },
    While {
        cond: JsExpr,
        body: Vec<JsStmt>,
    },
    ForOf {
        pat: JsPat,
        iter: JsExpr,
        body: Vec<JsStmt>,
    },
    Return(Option<JsExpr>),
    Break,
    Continue,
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
    Call {
        callee: Box<JsExpr>,
        args: Vec<JsExpr>,
    },
    Unary {
        op: &'static str,
        expr: Box<JsExpr>,
    },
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
