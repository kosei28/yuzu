//! Statement and block parsing.

use yuzu_diagnostics::ErrorCode;

use crate::SyntaxKind;

use super::{CompletedMarker, Parser};

impl Parser<'_> {
    pub(super) fn parse_block(&mut self) -> CompletedMarker {
        let m = self.start();
        if !self.expect(SyntaxKind::L_BRACE) {
            return self.complete(m, SyntaxKind::BLOCK);
        }
        let prev_brace = self.allow_brace_closure;
        let prev_fat = self.allow_fat_arrow_closure;
        self.allow_brace_closure = true;
        self.allow_fat_arrow_closure = true;
        while !self.at(SyntaxKind::R_BRACE) && !self.at_eof() {
            let before = self.pos;
            self.parse_stmt_or_tail_expr();
            if self.pos == before {
                let err = self.start();
                self.error_at_current(ErrorCode::E0104, "unexpected token in block");
                self.bump();
                self.complete(err, SyntaxKind::ERROR_NODE);
            }
        }
        self.allow_brace_closure = prev_brace;
        self.allow_fat_arrow_closure = prev_fat;
        self.expect(SyntaxKind::R_BRACE);
        self.complete(m, SyntaxKind::BLOCK)
    }

    fn parse_stmt_or_tail_expr(&mut self) {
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
            SyntaxKind::KW_DETACH => {
                let m = self.start();
                self.bump();
                self.parse_block();
                self.expect(SyntaxKind::SEMI);
                self.complete(m, SyntaxKind::DETACH_STMT);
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
                self.bump(); // Ident
                self.bump(); // `=`
                self.parse_expr();
                self.expect(SyntaxKind::SEMI);
                self.complete(m, SyntaxKind::ASSIGN_STMT);
            }
            _ => {
                let Some(expr) = self.parse_expr() else {
                    return;
                };
                if self.at(SyntaxKind::SEMI) {
                    let stmt = self.precede(expr);
                    self.bump();
                    self.complete(stmt, SyntaxKind::EXPR_STMT);
                } else if !self.at(SyntaxKind::R_BRACE) && !self.at_eof() {
                    let is_block_expr = matches!(
                        self.events.get(expr.pos),
                        Some(super::Event::Start {
                            kind: SyntaxKind::IF_EXPR
                                | SyntaxKind::MATCH_EXPR
                                | SyntaxKind::TRY_EXPR
                                | SyntaxKind::PROVIDE_EXPR
                                | SyntaxKind::BLOCK,
                            ..
                        })
                    );
                    let stmt = self.precede(expr);
                    if !is_block_expr {
                        self.error_at_current(
                            ErrorCode::E0104,
                            "expected `;` or `}` after expression",
                        );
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
