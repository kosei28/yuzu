//! Typed AST wrappers for statements.

use crate::{SyntaxKind, SyntaxNode, SyntaxToken};

use super::exprs::{BlockExpr, Expr};
use super::items::ConstDecl;
use super::pats::Pat;
use super::support::{
    AstNode, ast_node, child, child_after_token, children, first_token, has_token,
};
use super::types::Type;

ast_node!(LetStmt, LET_STMT);
ast_node!(AssignStmt, ASSIGN_STMT);
ast_node!(ForStmt, FOR_STMT);
ast_node!(WhileStmt, WHILE_STMT);
ast_node!(ReturnStmt, RETURN_STMT);
ast_node!(ThrowStmt, THROW_STMT);
ast_node!(BreakStmt, BREAK_STMT);
ast_node!(ContinueStmt, CONTINUE_STMT);
ast_node!(ExprStmt, EXPR_STMT);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Stmt {
    Let(LetStmt),
    Const(ConstDecl),
    Assign(AssignStmt),
    For(ForStmt),
    While(WhileStmt),
    Return(ReturnStmt),
    Throw(ThrowStmt),
    Break(BreakStmt),
    Continue(ContinueStmt),
    Expr(ExprStmt),
}

impl AstNode for Stmt {
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            SyntaxKind::LET_STMT
                | SyntaxKind::CONST_DECL
                | SyntaxKind::ASSIGN_STMT
                | SyntaxKind::FOR_STMT
                | SyntaxKind::WHILE_STMT
                | SyntaxKind::RETURN_STMT
                | SyntaxKind::THROW_STMT
                | SyntaxKind::BREAK_STMT
                | SyntaxKind::CONTINUE_STMT
                | SyntaxKind::EXPR_STMT
        )
    }

    fn cast(node: SyntaxNode) -> Option<Self> {
        Some(match node.kind() {
            SyntaxKind::LET_STMT => Self::Let(LetStmt(node)),
            SyntaxKind::CONST_DECL => Self::Const(ConstDecl(node)),
            SyntaxKind::ASSIGN_STMT => Self::Assign(AssignStmt(node)),
            SyntaxKind::FOR_STMT => Self::For(ForStmt(node)),
            SyntaxKind::WHILE_STMT => Self::While(WhileStmt(node)),
            SyntaxKind::RETURN_STMT => Self::Return(ReturnStmt(node)),
            SyntaxKind::THROW_STMT => Self::Throw(ThrowStmt(node)),
            SyntaxKind::BREAK_STMT => Self::Break(BreakStmt(node)),
            SyntaxKind::CONTINUE_STMT => Self::Continue(ContinueStmt(node)),
            SyntaxKind::EXPR_STMT => Self::Expr(ExprStmt(node)),
            _ => return None,
        })
    }

    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::Let(n) => &n.0,
            Self::Const(n) => &n.0,
            Self::Assign(n) => &n.0,
            Self::For(n) => &n.0,
            Self::While(n) => &n.0,
            Self::Return(n) => &n.0,
            Self::Throw(n) => &n.0,
            Self::Break(n) => &n.0,
            Self::Continue(n) => &n.0,
            Self::Expr(n) => &n.0,
        }
    }
}

impl LetStmt {
    #[must_use]
    pub fn is_mut(&self) -> bool {
        has_token(&self.0, SyntaxKind::KW_MUT)
    }

    #[must_use]
    pub fn pat(&self) -> Option<Pat> {
        child(&self.0)
    }

    #[must_use]
    pub fn ty(&self) -> Option<Type> {
        child_after_token(&self.0, SyntaxKind::COLON)
    }

    #[must_use]
    pub fn value(&self) -> Option<Expr> {
        child_after_token(&self.0, SyntaxKind::EQ)
    }
}

impl AssignStmt {
    #[must_use]
    pub fn target(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }

    #[must_use]
    pub fn value(&self) -> Option<Expr> {
        child_after_token(&self.0, SyntaxKind::EQ)
    }
}

impl ForStmt {
    #[must_use]
    pub fn is_comptime(&self) -> bool {
        has_token(&self.0, SyntaxKind::KW_COMPTIME)
    }

    #[must_use]
    pub fn pat(&self) -> Option<Pat> {
        child(&self.0)
    }

    #[must_use]
    pub fn iter(&self) -> Option<Expr> {
        let mut exprs: Vec<Expr> = children(&self.0).collect();
        if exprs.len() >= 2 || (exprs.len() == 1 && !matches!(exprs[0], Expr::Block(_))) {
            Some(exprs.remove(0))
        } else {
            None
        }
    }

    #[must_use]
    pub fn body(&self) -> Option<BlockExpr> {
        children::<BlockExpr>(&self.0).last()
    }
}

impl WhileStmt {
    #[must_use]
    pub fn cond(&self) -> Option<Expr> {
        let mut exprs: Vec<Expr> = children(&self.0).collect();
        if exprs.len() >= 2 || (exprs.len() == 1 && !matches!(exprs[0], Expr::Block(_))) {
            Some(exprs.remove(0))
        } else {
            None
        }
    }

    #[must_use]
    pub fn body(&self) -> Option<BlockExpr> {
        children::<BlockExpr>(&self.0).last()
    }
}

impl ReturnStmt {
    #[must_use]
    pub fn expr(&self) -> Option<Expr> {
        child(&self.0)
    }
}

impl ThrowStmt {
    #[must_use]
    pub fn expr(&self) -> Option<Expr> {
        child(&self.0)
    }
}

impl ExprStmt {
    #[must_use]
    pub fn expr(&self) -> Option<Expr> {
        child(&self.0)
    }
}
