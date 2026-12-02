//! Lowering of statements in block expressions and file-root top-level scope.

use yuzu_syntax::ast::{self, AstNode};

use crate::hir::{Expr, Pat, Stmt};
use crate::id::StmtId;
use crate::source_map::ExprOrigin;

use super::LowerCtx;

impl LowerCtx<'_> {
    pub(super) fn lower_stmt(&mut self, stmt_node: &ast::Stmt) -> Option<StmtId> {
        let range = stmt_node.range();
        let stmt =
            match stmt_node {
                ast::Stmt::Let(l) => {
                    let is_mut = l.is_mut();
                    let pat = l
                        .pat()
                        .map(|p| self.lower_pat(&p))
                        .unwrap_or_else(|| self.alloc_pat(Pat::Error, range));
                    let ty = l.ty().map(|t| self.lower_type(&t));
                    let value = l.value().map(|e| self.lower_expr(&e)).unwrap_or_else(|| {
                        self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range))
                    });
                    Stmt::Let {
                        is_mut,
                        pat,
                        ty,
                        value,
                    }
                }
                ast::Stmt::Const(c) => Stmt::Const(self.lower_const_decl(c)),
                ast::Stmt::Assign(a) => {
                    let target_tok = a.target()?;
                    let target = self.intern(target_tok.text());
                    let target_range = ast::token_range(&target_tok);
                    let value = a.value().map(|e| self.lower_expr(&e)).unwrap_or_else(|| {
                        self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range))
                    });
                    Stmt::Assign {
                        target,
                        target_range,
                        value,
                    }
                }
                ast::Stmt::For(f) => {
                    let is_comptime = f.is_comptime();
                    let pat = f
                        .pat()
                        .map(|p| self.lower_pat(&p))
                        .unwrap_or_else(|| self.alloc_pat(Pat::Error, range));
                    let iter = f.iter().map(|e| self.lower_expr(&e)).unwrap_or_else(|| {
                        self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range))
                    });
                    let body = f.body().map(|b| self.lower_block(&b)).unwrap_or_else(|| {
                        self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range))
                    });
                    Stmt::For {
                        is_comptime,
                        pat,
                        iter,
                        body,
                    }
                }
                ast::Stmt::While(w) => {
                    let cond = w.cond().map(|e| self.lower_expr(&e)).unwrap_or_else(|| {
                        self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range))
                    });
                    let body = w.body().map(|b| self.lower_block(&b)).unwrap_or_else(|| {
                        self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range))
                    });
                    Stmt::While { cond, body }
                }
                ast::Stmt::Return(r) => Stmt::Return(r.expr().map(|e| self.lower_expr(&e))),
                ast::Stmt::Throw(t) => {
                    let expr = t.expr().map(|e| self.lower_expr(&e)).unwrap_or_else(|| {
                        self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range))
                    });
                    Stmt::Throw(expr)
                }
                ast::Stmt::Break(_) => Stmt::Break,
                ast::Stmt::Continue(_) => Stmt::Continue,
                ast::Stmt::Expr(e) => {
                    let expr = e.expr().map(|n| self.lower_expr(&n)).unwrap_or_else(|| {
                        self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range))
                    });
                    Stmt::Expr(expr)
                }
            };
        Some(self.alloc_stmt(stmt, range))
    }
}
