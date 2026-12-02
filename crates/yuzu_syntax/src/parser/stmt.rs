//! Statement and block parsing.

use yuzu_diagnostics::ErrorCode;

use crate::SyntaxKind;

use super::event::CompletedMarker;
use super::{ExprRestrictions, Parser};

impl Parser<'_> {
    pub(super) fn parse_block(&mut self) -> CompletedMarker {
        let m = self.start();
        if !self.expect(SyntaxKind::L_BRACE) {
            return self.complete(m, SyntaxKind::BLOCK);
        }
        self.with_restrictions(ExprRestrictions::UNRESTRICTED, |p| {
            while !p.at(SyntaxKind::R_BRACE) && !p.at_eof() {
                let before = p.pos;
                p.parse_stmt_or_tail_expr(true);
                if p.pos == before {
                    let err = p.start();
                    p.error_at_current(ErrorCode::E0104, "unexpected token in block");
                    p.bump();
                    p.complete(err, SyntaxKind::ERROR_NODE);
                }
            }
        });
        self.expect(SyntaxKind::R_BRACE);
        self.complete(m, SyntaxKind::BLOCK)
    }

    pub(super) fn parse_stmt_or_tail_expr(&mut self, allow_tail_expr: bool) {
        match self.current() {
            SyntaxKind::KW_LET => {
                let m = self.start();
                self.bump();
                self.eat(SyntaxKind::KW_MUT);
                self.parse_pat();
                if self.eat(SyntaxKind::COLON) {
                    self.parse_type();
                }
                self.expect(SyntaxKind::EQ);
                self.parse_expr();
                self.expect(SyntaxKind::SEMI);
                self.complete(m, SyntaxKind::LET_STMT);
            }
            SyntaxKind::KW_CONST => {
                let m = self.start();
                self.bump();
                self.expect(SyntaxKind::IDENT);
                self.expect(SyntaxKind::COLON);
                self.parse_type();
                self.expect(SyntaxKind::EQ);
                self.parse_expr();
                self.expect(SyntaxKind::SEMI);
                self.complete(m, SyntaxKind::CONST_DECL);
            }
            SyntaxKind::KW_COMPTIME if self.nth(1) == SyntaxKind::KW_FOR => {
                self.parse_for_stmt();
            }
            SyntaxKind::KW_FOR => {
                self.parse_for_stmt();
            }
            SyntaxKind::KW_WHILE => {
                let m = self.start();
                self.bump();
                self.parse_header_expr();
                self.parse_block();
                self.complete(m, SyntaxKind::WHILE_STMT);
            }
            SyntaxKind::KW_RETURN => {
                let m = self.start();
                self.bump();
                if !self.at(SyntaxKind::SEMI) && !self.at(SyntaxKind::R_BRACE) {
                    self.parse_expr();
                }
                self.expect(SyntaxKind::SEMI);
                self.complete(m, SyntaxKind::RETURN_STMT);
            }
            SyntaxKind::KW_THROW => {
                let m = self.start();
                self.bump();
                self.parse_expr();
                self.expect(SyntaxKind::SEMI);
                self.complete(m, SyntaxKind::THROW_STMT);
            }
            SyntaxKind::KW_BREAK => {
                let m = self.start();
                self.bump();
                self.expect(SyntaxKind::SEMI);
                self.complete(m, SyntaxKind::BREAK_STMT);
            }
            SyntaxKind::KW_CONTINUE => {
                let m = self.start();
                self.bump();
                self.expect(SyntaxKind::SEMI);
                self.complete(m, SyntaxKind::CONTINUE_STMT);
            }
            SyntaxKind::IDENT if self.nth(1) == SyntaxKind::EQ => {
                let m = self.start();
                self.bump();
                self.bump();
                self.parse_expr();
                self.expect(SyntaxKind::SEMI);
                self.complete(m, SyntaxKind::ASSIGN_STMT);
            }
            _ => {
                let Some(expr) = self.parse_stmt_expr() else {
                    return;
                };
                if self.at(SyntaxKind::SEMI) {
                    let stmt = self.precede(expr);
                    self.bump();
                    self.complete(stmt, SyntaxKind::EXPR_STMT);
                } else if !allow_tail_expr || (!self.at(SyntaxKind::R_BRACE) && !self.at_eof()) {
                    let is_block_expr = self
                        .completed_kind(expr)
                        .is_some_and(SyntaxKind::is_block_like_expr);
                    let stmt = self.precede(expr);
                    if !is_block_expr {
                        let msg = if allow_tail_expr {
                            "expected `;` or `}` after expression"
                        } else {
                            "expected `;` after top-level expression"
                        };
                        self.error_at_current(ErrorCode::E0104, msg);
                    }
                    self.complete(stmt, SyntaxKind::EXPR_STMT);
                }
            }
        }
    }

    fn parse_for_stmt(&mut self) {
        let m = self.start();
        self.eat(SyntaxKind::KW_COMPTIME);
        self.expect(SyntaxKind::KW_FOR);
        self.parse_pat();
        self.expect(SyntaxKind::KW_IN);
        self.parse_header_expr();
        self.parse_block();
        self.complete(m, SyntaxKind::FOR_STMT);
    }
}
