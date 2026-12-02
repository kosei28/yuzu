//! Lowering of expressions, blocks, pipes, `if` chains, `match`/`try` arms, and closures.

use yuzu_syntax::SyntaxKind;
use yuzu_syntax::ast::{self, AstNode};

use crate::hir::*;
use crate::id::ExprId;
use crate::source_map::ExprOrigin;

use super::LowerCtx;

impl LowerCtx<'_> {
    pub(super) fn lower_block(&mut self, block: &ast::BlockExpr) -> ExprId {
        let range = block.range();
        let mut stmts = Vec::new();
        for s in block.stmts() {
            if let Some(stmt_id) = self.lower_stmt(&s) {
                stmts.push(stmt_id);
            }
        }
        let tail = block.tail_expr().map(|e| self.lower_expr(&e));
        self.alloc_expr(Expr::Block { stmts, tail }, ExprOrigin::Direct(range))
    }

    pub(super) fn lower_expr(&mut self, expr: &ast::Expr) -> ExprId {
        let range = expr.range();
        match expr {
            ast::Expr::Paren(p) => p
                .expr()
                .map(|n| self.lower_expr(&n))
                .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range))),
            ast::Expr::Unit(_) => {
                self.alloc_expr(Expr::Literal(Literal::Unit), ExprOrigin::Direct(range))
            }
            ast::Expr::Literal(lit) => {
                let val = self.lower_literal(lit.syntax(), false);
                self.alloc_expr(Expr::Literal(val), ExprOrigin::Direct(range))
            }
            ast::Expr::Path(p) => {
                let segs = p.segments().into_iter().map(|s| self.intern(&s)).collect();
                self.alloc_expr(Expr::Path(segs), ExprOrigin::Direct(range))
            }
            ast::Expr::Variant(v) => {
                let Some(tag_tok) = v.tag() else {
                    return self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range));
                };
                let tag = self.intern(tag_tok.text().trim_start_matches('#'));
                let payload = v.payload().map(|n| self.lower_expr(&n));
                self.alloc_expr(Expr::Variant { tag, payload }, ExprOrigin::Direct(range))
            }
            ast::Expr::Record(r) => {
                let spread = r
                    .spread()
                    .and_then(|sp| sp.expr())
                    .map(|e| self.lower_expr(&e));
                let mut fields = Vec::new();
                for f in r.fields() {
                    if let Some(ident) = f.name() {
                        let field_sym = self.intern(ident.text());
                        let field_range = ast::token_range(&ident);
                        let val = f.value().map(|n| self.lower_expr(&n)).unwrap_or_else(|| {
                            // Shorthand `{ id }` lowers to `{ id: id }` with shorthand origin metadata.
                            self.alloc_expr(
                                Expr::Path(vec![field_sym]),
                                ExprOrigin::RecordShorthand(field_range),
                            )
                        });
                        fields.push((field_sym, val));
                    }
                }
                self.alloc_expr(Expr::Record { spread, fields }, ExprOrigin::Direct(range))
            }
            ast::Expr::Array(a) => {
                let elems = a.elements().map(|n| self.lower_expr(&n)).collect();
                self.alloc_expr(Expr::Array(elems), ExprOrigin::Direct(range))
            }
            ast::Expr::Tuple(t) => {
                let elems: Vec<ExprId> = t.elements().map(|n| self.lower_expr(&n)).collect();
                if elems.len() == 1 {
                    return elems[0];
                }
                self.alloc_expr(Expr::Tuple(elems), ExprOrigin::Direct(range))
            }
            ast::Expr::Unary(u) => {
                let Some(op_tok) = u.op_token() else {
                    return self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range));
                };
                let op = match op_tok.kind() {
                    SyntaxKind::BANG => UnaryOp::Not,
                    SyntaxKind::KW_AWAIT => UnaryOp::Await,
                    _ => UnaryOp::Neg,
                };
                // Fold unary `-` directly onto an integer literal so `-9007199254740991` stays in range.
                if op == UnaryOp::Neg
                    && let Some(ast::Expr::Literal(lit_node)) = u.expr()
                    && ast::has_token(lit_node.syntax(), SyntaxKind::INT_LIT)
                {
                    let lit = self.lower_literal(lit_node.syntax(), true);
                    return self.alloc_expr(Expr::Literal(lit), ExprOrigin::Direct(range));
                }
                let inner = u
                    .expr()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                self.alloc_expr(Expr::Unary { op, expr: inner }, ExprOrigin::Direct(range))
            }
            ast::Expr::Binary(b) => {
                let Some(op_tok) = b.op_token() else {
                    return self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range));
                };
                let op = match op_tok.kind() {
                    SyntaxKind::PLUS => BinaryOp::Add,
                    SyntaxKind::MINUS => BinaryOp::Sub,
                    SyntaxKind::STAR => BinaryOp::Mul,
                    SyntaxKind::SLASH => BinaryOp::Div,
                    SyntaxKind::PLUS2 => BinaryOp::Concat,
                    SyntaxKind::EQ2 => BinaryOp::Eq,
                    SyntaxKind::BANG_EQ => BinaryOp::Neq,
                    SyntaxKind::LT => BinaryOp::Lt,
                    SyntaxKind::LT_EQ => BinaryOp::LtEq,
                    SyntaxKind::GT => BinaryOp::Gt,
                    SyntaxKind::GT_EQ => BinaryOp::GtEq,
                    SyntaxKind::AMP2 => BinaryOp::And,
                    _ => BinaryOp::Or,
                };
                let lhs = b
                    .lhs()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                let rhs = b
                    .rhs()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                self.alloc_expr(Expr::Binary { op, lhs, rhs }, ExprOrigin::Direct(range))
            }
            ast::Expr::Pipe(p) => {
                let lhs = p
                    .lhs()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                if let Some(ast::Expr::Call(call)) = p.rhs() {
                    let callee_node = call.callee();
                    let callee_range = callee_node.as_ref().map_or(range, AstNode::range);
                    let callee = callee_node.map(|n| self.lower_expr(&n)).unwrap_or_else(|| {
                        self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range))
                    });
                    let type_args = call
                        .type_args()
                        .map(|ta| self.lower_type_args(&ta))
                        .unwrap_or_default();
                    let mut args = vec![lhs];
                    if let Some(arg_list) = call.arg_list() {
                        for arg in arg_list.args() {
                            args.push(self.lower_expr(&arg));
                        }
                    }
                    return self.alloc_expr(
                        Expr::Call {
                            callee,
                            type_args,
                            args,
                        },
                        ExprOrigin::DesugaredPipe {
                            pipe_range: range,
                            callee_range,
                        },
                    );
                }
                self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range))
            }
            ast::Expr::Field(f) => {
                let Some(field_tok) = f.field() else {
                    return self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range));
                };
                let base = f
                    .base()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                let field = self.intern(field_tok.text());
                self.alloc_expr(Expr::Field { base, field }, ExprOrigin::Direct(range))
            }
            ast::Expr::Call(c) => {
                let callee = c
                    .callee()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                let type_args = c
                    .type_args()
                    .map(|ta| self.lower_type_args(&ta))
                    .unwrap_or_default();
                let args = c
                    .arg_list()
                    .map(|al| al.args().map(|a| self.lower_expr(&a)).collect())
                    .unwrap_or_default();
                self.alloc_expr(
                    Expr::Call {
                        callee,
                        type_args,
                        args,
                    },
                    ExprOrigin::Direct(range),
                )
            }
            ast::Expr::Block(b) => self.lower_block(b),
            ast::Expr::If(i) => self.lower_if_expr(i, false),
            ast::Expr::Match(m) => {
                let scrutinee = m
                    .scrutinee()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                let arms = m.arms().map(|arm| self.lower_match_arm(&arm)).collect();
                self.alloc_expr(Expr::Match { scrutinee, arms }, ExprOrigin::Direct(range))
            }
            ast::Expr::Try(t) => {
                let body = t
                    .body()
                    .map(|b| self.lower_block(&b))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                let catch_binder = t.catch_binder().map(|tok| SpannedSym {
                    sym: self.intern(tok.text()),
                    range: ast::token_range(&tok),
                });
                let arms = t.arms().map(|arm| self.lower_match_arm(&arm)).collect();
                self.alloc_expr(
                    Expr::Try {
                        body,
                        catch_binder,
                        arms,
                    },
                    ExprOrigin::Direct(range),
                )
            }
            ast::Expr::PerformAsk(_) => {
                self.alloc_expr(Expr::PerformAsk, ExprOrigin::Direct(range))
            }
            ast::Expr::Provide(p) => {
                let env = p
                    .env()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                let body = p
                    .body()
                    .map(|b| self.lower_block(&b))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                self.alloc_expr(Expr::Provide { env, body }, ExprOrigin::Direct(range))
            }
            ast::Expr::Throw(t) => {
                let inner = t
                    .expr()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                self.alloc_expr(Expr::Throw(inner), ExprOrigin::Direct(range))
            }
            ast::Expr::Closure(c) => {
                let is_async = c.is_async();
                let params = c
                    .params()
                    .map(|p| ClosureParam {
                        name: p.name().map(|t| self.intern(t.text())),
                        ty: p.ty().map(|n| self.lower_type(&n)),
                        range: p.range(),
                    })
                    .collect();
                let ret_ty = c.ret_ty().map(|n| self.lower_type(&n));
                let effects = c
                    .effect_clause()
                    .map(|ec| self.lower_effects(&ec))
                    .unwrap_or_default();
                let body = c
                    .body()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                self.alloc_expr(
                    Expr::Closure {
                        is_async,
                        params,
                        ret_ty,
                        effects,
                        body,
                    },
                    ExprOrigin::Direct(range),
                )
            }
        }
    }

    fn lower_if_expr(&mut self, node: &ast::IfExpr, inherited_comptime: bool) -> ExprId {
        let range = node.range();
        let is_comptime = inherited_comptime || node.is_comptime();
        let cond = node
            .cond()
            .map(|n| self.lower_expr(&n))
            .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
        let then_branch = node
            .then_branch()
            .map(|b| self.lower_block(&b))
            .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
        let else_branch = node.else_branch().map(|n| match &n {
            ast::Expr::If(else_if) => self.lower_if_expr(else_if, is_comptime),
            _ => self.lower_expr(&n),
        });
        self.alloc_expr(
            Expr::If {
                is_comptime,
                cond,
                then_branch,
                else_branch,
            },
            ExprOrigin::Direct(range),
        )
    }

    fn lower_match_arm(&mut self, arm: &ast::MatchArm) -> MatchArm {
        let range = arm.range();
        let pat = arm
            .pat()
            .map(|p| self.lower_pat(&p))
            .unwrap_or_else(|| self.alloc_pat(Pat::Error, range));
        let guard = arm
            .guard()
            .and_then(|g| g.expr())
            .map(|e| self.lower_expr(&e));
        let body = arm
            .body()
            .map(|e| self.lower_expr(&e))
            .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
        MatchArm {
            pat,
            guard,
            body,
            range,
        }
    }
}
