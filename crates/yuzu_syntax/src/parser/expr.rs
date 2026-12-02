//! Pratt expression parser implementing Yuzu §4.1 precedence and §11 grammar.

use yuzu_diagnostics::ErrorCode;

use crate::SyntaxKind;

use super::event::CompletedMarker;
use super::{ExprRestrictions, Parser};

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Assoc {
    Left,
    NonAssoc,
}

fn infix_bp(kind: SyntaxKind) -> Option<(u8, u8, Assoc)> {
    Some(match kind {
        SyntaxKind::PIPE_GT => (10, 11, Assoc::Left),
        SyntaxKind::PIPE2 => (20, 21, Assoc::Left),
        SyntaxKind::AMP2 => (30, 31, Assoc::Left),
        SyntaxKind::EQ2 | SyntaxKind::BANG_EQ => (40, 41, Assoc::NonAssoc),
        SyntaxKind::LT | SyntaxKind::LT_EQ | SyntaxKind::GT | SyntaxKind::GT_EQ => {
            (50, 51, Assoc::NonAssoc)
        }
        SyntaxKind::PLUS | SyntaxKind::MINUS | SyntaxKind::PLUS2 => (60, 61, Assoc::Left),
        SyntaxKind::STAR | SyntaxKind::SLASH => (70, 71, Assoc::Left),
        _ => return None,
    })
}

const PREFIX_BP: u8 = 80;

impl Parser<'_> {
    pub(super) fn parse_expr(&mut self) -> Option<CompletedMarker> {
        self.parse_expr_bp(0)
    }

    /// Parse an expression in statement position: stops immediately after a block-like primary
    /// expression (`{ ... }`, `if`, `match`, `try`, `provide`) when followed by `-`, so a
    /// following unary `-x` statement is never misparsed as binary subtraction.
    pub(super) fn parse_stmt_expr(&mut self) -> Option<CompletedMarker> {
        let lhs = self.parse_prefix_or_postfix()?;
        if self
            .completed_kind(lhs)
            .is_some_and(SyntaxKind::is_block_like_expr)
            && self.at(SyntaxKind::MINUS)
        {
            return Some(lhs);
        }
        self.parse_expr_bp_with_lhs(lhs, 0)
    }

    pub(super) fn parse_header_expr(&mut self) -> Option<CompletedMarker> {
        self.with_restrictions(ExprRestrictions::HEADER, |p| p.parse_expr_bp(0))
    }

    fn parse_nested_expr(&mut self) -> Option<CompletedMarker> {
        self.with_restrictions(ExprRestrictions::UNRESTRICTED, Self::parse_expr)
    }

    fn parse_expr_bp(&mut self, min_bp: u8) -> Option<CompletedMarker> {
        let lhs = self.parse_prefix_or_postfix()?;
        self.parse_expr_bp_with_lhs(lhs, min_bp)
    }

    fn parse_expr_bp_with_lhs(
        &mut self,
        mut lhs: CompletedMarker,
        min_bp: u8,
    ) -> Option<CompletedMarker> {
        let mut prev_non_assoc_bp: Option<u8> = None;

        while let Some((l_bp, r_bp, assoc)) = infix_bp(self.current()) {
            if l_bp < min_bp {
                break;
            }
            if assoc == Assoc::NonAssoc && prev_non_assoc_bp == Some(l_bp) {
                self.error_at_current(
                    ErrorCode::E0105,
                    "comparison operators are non-associative and cannot be chained",
                );
            }

            let op = self.current();
            let m = self.precede(lhs);
            self.bump();

            if op == SyntaxKind::PIPE_GT {
                let rhs_span = self.current_span();
                let rhs = self.parse_expr_bp(r_bp);
                if let Some(rhs_cm) = rhs
                    && self.completed_kind(rhs_cm) != Some(SyntaxKind::CALL_EXPR)
                {
                    let msg = "right-hand side of `|>` must be a call expression (e.g. `x |> f()`)";
                    self.diagnostics.push(
                        yuzu_diagnostics::Diagnostic::error(ErrorCode::E0107, msg)
                            .with_primary_label(rhs_span, msg),
                    );
                }
                lhs = self.complete(m, SyntaxKind::PIPE_EXPR);
            } else {
                self.parse_expr_bp(r_bp);
                lhs = self.complete(m, SyntaxKind::BINARY_EXPR);
            }

            prev_non_assoc_bp = if assoc == Assoc::NonAssoc {
                Some(l_bp)
            } else {
                None
            };
        }

        Some(lhs)
    }

    fn parse_prefix_or_postfix(&mut self) -> Option<CompletedMarker> {
        if matches!(
            self.current(),
            SyntaxKind::BANG | SyntaxKind::MINUS | SyntaxKind::KW_AWAIT
        ) {
            let m = self.start();
            self.bump();
            self.parse_expr_bp(PREFIX_BP);
            return Some(self.complete(m, SyntaxKind::UNARY_EXPR));
        }

        let mut lhs = self.parse_primary()?;
        let mut is_block_like = self
            .completed_kind(lhs)
            .is_some_and(SyntaxKind::is_block_like_expr);
        loop {
            match self.current() {
                SyntaxKind::DOT => {
                    let m = self.precede(lhs);
                    self.bump();
                    self.expect(SyntaxKind::IDENT);
                    lhs = self.complete(m, SyntaxKind::FIELD_EXPR);
                    is_block_like = false;
                }
                SyntaxKind::LT if !is_block_like && self.is_type_arg_list_before_call() => {
                    let m = self.precede(lhs);
                    self.parse_type_args();
                    self.parse_arg_list();
                    lhs = self.complete(m, SyntaxKind::CALL_EXPR);
                }
                SyntaxKind::L_PAREN if !is_block_like => {
                    let m = self.precede(lhs);
                    self.parse_arg_list();
                    lhs = self.complete(m, SyntaxKind::CALL_EXPR);
                }
                _ => break,
            }
        }
        Some(lhs)
    }

    fn parse_primary(&mut self) -> Option<CompletedMarker> {
        if self.is_closure_start() {
            return Some(self.parse_closure_expr());
        }

        match self.current() {
            SyntaxKind::KW_TRUE
            | SyntaxKind::KW_FALSE
            | SyntaxKind::INT_LIT
            | SyntaxKind::FLOAT_LIT
            | SyntaxKind::BIGINT_LIT
            | SyntaxKind::STRING_LIT => {
                let m = self.start();
                self.bump();
                Some(self.complete(m, SyntaxKind::LITERAL_EXPR))
            }
            SyntaxKind::IDENT => {
                let m = self.start();
                self.bump();
                while self.eat(SyntaxKind::COLON2) {
                    self.expect(SyntaxKind::IDENT);
                }
                Some(self.complete(m, SyntaxKind::PATH_EXPR))
            }
            SyntaxKind::VARIANT_TAG => {
                let m = self.start();
                self.bump();
                if self.eat(SyntaxKind::L_PAREN) {
                    self.parse_nested_expr();
                    self.expect(SyntaxKind::R_PAREN);
                }
                Some(self.complete(m, SyntaxKind::VARIANT_EXPR))
            }
            SyntaxKind::L_BRACE => {
                if self.is_record_literal_start() {
                    Some(self.parse_record_expr())
                } else {
                    Some(self.parse_block())
                }
            }
            SyntaxKind::L_BRACKET => {
                let m = self.start();
                self.bump();
                self.parse_delimited(SyntaxKind::R_BRACKET, SyntaxKind::COMMA, |p| {
                    p.parse_nested_expr().is_some()
                });
                self.expect(SyntaxKind::R_BRACKET);
                Some(self.complete(m, SyntaxKind::ARRAY_EXPR))
            }
            SyntaxKind::L_PAREN => {
                let m = self.start();
                self.bump();
                if self.eat(SyntaxKind::R_PAREN) {
                    return Some(self.complete(m, SyntaxKind::UNIT_EXPR));
                }
                self.parse_nested_expr();
                if self.eat(SyntaxKind::COMMA) {
                    let mut count = 1usize;
                    self.parse_delimited(SyntaxKind::R_PAREN, SyntaxKind::COMMA, |p| {
                        let parsed = p.parse_nested_expr().is_some();
                        if parsed {
                            count += 1;
                        }
                        parsed
                    });
                    if count == 1 {
                        self.error_at_current(
                            ErrorCode::E0104,
                            "1-element tuple is not supported in Yuzu; tuples require at least 2 elements",
                        );
                    }
                    self.expect(SyntaxKind::R_PAREN);
                    Some(self.complete(m, SyntaxKind::TUPLE_EXPR))
                } else {
                    self.expect(SyntaxKind::R_PAREN);
                    Some(self.complete(m, SyntaxKind::PAREN_EXPR))
                }
            }
            SyntaxKind::KW_IF => Some(self.parse_if_expr()),
            SyntaxKind::KW_COMPTIME if self.nth(1) == SyntaxKind::KW_IF => {
                Some(self.parse_if_expr())
            }
            SyntaxKind::KW_MATCH => Some(self.parse_match_expr()),
            SyntaxKind::KW_TRY => Some(self.parse_try_expr()),
            SyntaxKind::KW_PERFORM => {
                let m = self.start();
                self.bump();
                if self.at_contextual_kw("Ask") {
                    self.bump();
                } else {
                    self.error_at_current(ErrorCode::E0104, "expected `Ask` after `perform`");
                }
                self.expect(SyntaxKind::L_PAREN);
                self.expect(SyntaxKind::R_PAREN);
                Some(self.complete(m, SyntaxKind::PERFORM_ASK_EXPR))
            }
            SyntaxKind::KW_PROVIDE => {
                let m = self.start();
                self.bump();
                self.parse_header_expr();
                self.parse_block();
                Some(self.complete(m, SyntaxKind::PROVIDE_EXPR))
            }
            SyntaxKind::KW_THROW => {
                let m = self.start();
                self.bump();
                self.parse_expr();
                Some(self.complete(m, SyntaxKind::THROW_EXPR))
            }
            _ => {
                self.error_at_current(ErrorCode::E0104, "expected expression");
                None
            }
        }
    }

    fn parse_record_expr(&mut self) -> CompletedMarker {
        let m = self.start();
        self.bump();
        if self.at(SyntaxKind::DOT3) {
            let sp = self.start();
            self.bump();
            self.parse_nested_expr();
            self.complete(sp, SyntaxKind::RECORD_SPREAD);
            self.eat(SyntaxKind::COMMA);
        }
        self.parse_delimited(SyntaxKind::R_BRACE, SyntaxKind::COMMA, |p| {
            let f = p.start();
            if !p.expect(SyntaxKind::IDENT) {
                p.abandon(f);
                return false;
            }
            if p.eat(SyntaxKind::COLON) {
                p.parse_nested_expr();
            }
            p.complete(f, SyntaxKind::RECORD_FIELD);
            true
        });
        self.expect(SyntaxKind::R_BRACE);
        self.complete(m, SyntaxKind::RECORD_EXPR)
    }

    fn parse_if_expr(&mut self) -> CompletedMarker {
        let m = self.start();
        self.eat(SyntaxKind::KW_COMPTIME);
        self.expect(SyntaxKind::KW_IF);
        self.parse_header_expr();
        self.parse_block();
        if self.eat(SyntaxKind::KW_ELSE) {
            if self.at(SyntaxKind::KW_IF)
                || (self.at(SyntaxKind::KW_COMPTIME) && self.nth(1) == SyntaxKind::KW_IF)
            {
                self.parse_if_expr();
            } else {
                self.parse_block();
            }
        }
        self.complete(m, SyntaxKind::IF_EXPR)
    }

    fn parse_match_expr(&mut self) -> CompletedMarker {
        let m = self.start();
        self.bump();
        self.parse_header_expr();
        self.expect(SyntaxKind::L_BRACE);
        while !self.at(SyntaxKind::R_BRACE) && !self.at_eof() {
            let before = self.pos;
            self.parse_match_arm();
            if self.pos == before {
                self.error_at_current(ErrorCode::E0104, "unexpected token in `match`");
                self.bump();
            }
        }
        self.expect(SyntaxKind::R_BRACE);
        self.complete(m, SyntaxKind::MATCH_EXPR)
    }

    fn parse_try_expr(&mut self) -> CompletedMarker {
        let m = self.start();
        self.bump();
        self.parse_block();
        self.expect(SyntaxKind::KW_CATCH);
        if self.at(SyntaxKind::IDENT) || self.at(SyntaxKind::UNDERSCORE) {
            self.bump();
        } else {
            self.error_at_current(ErrorCode::E0104, "expected identifier or `_` after `catch`");
        }
        self.expect(SyntaxKind::L_BRACE);
        while !self.at(SyntaxKind::R_BRACE) && !self.at_eof() {
            let before = self.pos;
            self.parse_match_arm();
            if self.pos == before {
                self.error_at_current(ErrorCode::E0104, "unexpected token in `catch`");
                self.bump();
            }
        }
        self.expect(SyntaxKind::R_BRACE);
        self.complete(m, SyntaxKind::TRY_EXPR)
    }

    fn parse_match_arm(&mut self) {
        let m = self.start();
        if self.parse_pat().is_none() {
            self.abandon(m);
            return;
        }
        if self.at(SyntaxKind::KW_IF) {
            let g = self.start();
            self.bump();
            self.with_restrictions(ExprRestrictions::GUARD, Self::parse_expr);
            self.complete(g, SyntaxKind::MATCH_GUARD);
        }
        self.expect(SyntaxKind::FAT_ARROW);
        let body = self.parse_nested_expr();
        let is_block = body.is_some_and(|cm| self.completed_kind(cm) == Some(SyntaxKind::BLOCK));
        if is_block {
            self.eat(SyntaxKind::COMMA);
        } else if !self.at(SyntaxKind::R_BRACE) {
            self.expect(SyntaxKind::COMMA);
        } else {
            self.eat(SyntaxKind::COMMA);
        }
        self.complete(m, SyntaxKind::MATCH_ARM);
    }

    fn parse_closure_expr(&mut self) -> CompletedMarker {
        let m = self.start();
        self.eat(SyntaxKind::KW_ASYNC);
        self.expect(SyntaxKind::L_PAREN);
        self.parse_delimited(SyntaxKind::R_PAREN, SyntaxKind::COMMA, |p| {
            let param = p.start();
            if !p.expect(SyntaxKind::IDENT) {
                p.abandon(param);
                return false;
            }
            if p.eat(SyntaxKind::COLON) {
                p.parse_type();
            }
            p.complete(param, SyntaxKind::CLOSURE_PARAM);
            true
        });
        self.expect(SyntaxKind::R_PAREN);
        if self.eat(SyntaxKind::ARROW) {
            self.parse_type();
            if self.at(SyntaxKind::BANG) {
                self.parse_effect_clause();
            }
        }
        if self.eat(SyntaxKind::FAT_ARROW) {
            self.parse_expr();
        } else {
            self.parse_block();
        }
        self.complete(m, SyntaxKind::CLOSURE_EXPR)
    }

    fn parse_arg_list(&mut self) {
        let m = self.start();
        self.expect(SyntaxKind::L_PAREN);
        self.parse_delimited(SyntaxKind::R_PAREN, SyntaxKind::COMMA, |p| {
            p.parse_nested_expr().is_some()
        });
        self.expect(SyntaxKind::R_PAREN);
        self.complete(m, SyntaxKind::ARG_LIST);
    }
}
