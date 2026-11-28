//! Pratt expression parser implementing Yuzu §4.1 precedence and §11 grammar.

use yuzu_diagnostics::ErrorCode;

use crate::SyntaxKind;

use super::{CompletedMarker, Parser};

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

    fn parse_expr_bp(&mut self, min_bp: u8) -> Option<CompletedMarker> {
        let mut lhs = self.parse_prefix_or_postfix()?;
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
                // Pipe RHS must be a call form `f(args)` or `f()`
                if let Some(rhs_cm) = rhs {
                    let is_call = matches!(
                        self.events.get(rhs_cm.pos),
                        Some(super::Event::Start {
                            kind: SyntaxKind::CALL_EXPR,
                            ..
                        })
                    );
                    if !is_call {
                        let msg =
                            "right-hand side of `|>` must be a call expression (e.g. `x |> f()`)";
                        self.diagnostics.push(
                            yuzu_diagnostics::Diagnostic::error(ErrorCode::E0107, msg)
                                .with_primary_label(rhs_span, msg),
                        );
                    }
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
        loop {
            match self.current() {
                SyntaxKind::DOT => {
                    let m = self.precede(lhs);
                    self.bump();
                    self.expect(SyntaxKind::IDENT);
                    lhs = self.complete(m, SyntaxKind::FIELD_EXPR);
                }
                SyntaxKind::L_PAREN => {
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
                let path = self.complete(m, SyntaxKind::PATH_EXPR);
                if self.is_type_arg_list_before_call() {
                    let call = self.precede(path);
                    self.parse_type_args();
                    self.parse_arg_list();
                    Some(self.complete(call, SyntaxKind::CALL_EXPR))
                } else {
                    Some(path)
                }
            }
            SyntaxKind::VARIANT_TAG => {
                let m = self.start();
                self.bump();
                if self.eat(SyntaxKind::L_PAREN) {
                    self.parse_expr();
                    self.expect(SyntaxKind::R_PAREN);
                }
                Some(self.complete(m, SyntaxKind::VARIANT_EXPR))
            }
            SyntaxKind::L_BRACE => {
                if self.is_record_literal_start() {
                    Some(self.parse_record_expr())
                } else {
                    let m = self.start();
                    self.bump();
                    while !self.at(SyntaxKind::R_BRACE) && !self.at_eof() {
                        let before = self.pos;
                        self.parse_block_item_inline();
                        if self.pos == before {
                            self.error_at_current(ErrorCode::E0104, "unexpected token in block");
                            self.bump();
                        }
                    }
                    self.expect(SyntaxKind::R_BRACE);
                    Some(self.complete(m, SyntaxKind::BLOCK))
                }
            }
            SyntaxKind::L_BRACKET => {
                let m = self.start();
                self.bump();
                while !self.at(SyntaxKind::R_BRACKET) && !self.at_eof() {
                    let before = self.pos;
                    self.parse_expr();
                    if !self.eat(SyntaxKind::COMMA) {
                        break;
                    }
                    if self.pos == before {
                        self.bump();
                    }
                }
                self.expect(SyntaxKind::R_BRACKET);
                Some(self.complete(m, SyntaxKind::ARRAY_EXPR))
            }
            SyntaxKind::L_PAREN => {
                let m = self.start();
                self.bump();
                if self.eat(SyntaxKind::R_PAREN) {
                    return Some(self.complete(m, SyntaxKind::UNIT_EXPR));
                }
                self.parse_expr();
                if self.eat(SyntaxKind::COMMA) {
                    while !self.at(SyntaxKind::R_PAREN) && !self.at_eof() {
                        let before = self.pos;
                        self.parse_expr();
                        if !self.eat(SyntaxKind::COMMA) {
                            break;
                        }
                        if self.pos == before {
                            self.bump();
                        }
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
                if self.at(SyntaxKind::IDENT) && self.nth_text(0) == "Ask" {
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
                self.parse_expr();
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

    fn parse_block_item_inline(&mut self) {
        // Reuses statement parser inside expression-position block
        // Wrap single statement via stmt logic
        match self.current() {
            SyntaxKind::KW_LET
            | SyntaxKind::KW_CONST
            | SyntaxKind::KW_FOR
            | SyntaxKind::KW_WHILE
            | SyntaxKind::KW_DETACH
            | SyntaxKind::KW_RETURN
            | SyntaxKind::KW_THROW
            | SyntaxKind::KW_BREAK
            | SyntaxKind::KW_CONTINUE => {
                // Delegate via block statement helper
                self.parse_inline_block_stmt();
            }
            SyntaxKind::KW_COMPTIME if self.nth(1) == SyntaxKind::KW_FOR => {
                self.parse_inline_block_stmt();
            }
            SyntaxKind::IDENT if self.nth(1) == SyntaxKind::EQ => {
                self.parse_inline_block_stmt();
            }
            _ => {
                if let Some(expr) = self.parse_expr() {
                    if self.at(SyntaxKind::SEMI) {
                        let stmt = self.precede(expr);
                        self.bump();
                        self.complete(stmt, SyntaxKind::EXPR_STMT);
                    }
                }
            }
        }
    }

    fn parse_inline_block_stmt(&mut self) {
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
            SyntaxKind::KW_FOR | SyntaxKind::KW_COMPTIME => {
                let m = self.start();
                self.eat(SyntaxKind::KW_COMPTIME);
                self.expect(SyntaxKind::KW_FOR);
                self.parse_pat();
                self.expect(SyntaxKind::KW_IN);
                self.parse_expr();
                self.parse_block();
                self.complete(m, SyntaxKind::FOR_STMT);
            }
            SyntaxKind::KW_WHILE => {
                let m = self.start();
                self.bump();
                self.parse_expr();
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
                self.bump();
                self.bump();
                self.parse_expr();
                self.expect(SyntaxKind::SEMI);
                self.complete(m, SyntaxKind::ASSIGN_STMT);
            }
            _ => {}
        }
    }

    fn parse_record_expr(&mut self) -> CompletedMarker {
        let m = self.start();
        self.bump(); // `{`
        if self.at(SyntaxKind::DOT3) {
            let sp = self.start();
            self.bump();
            self.parse_expr();
            self.complete(sp, SyntaxKind::RECORD_SPREAD);
            self.eat(SyntaxKind::COMMA);
        }
        while !self.at(SyntaxKind::R_BRACE) && !self.at_eof() {
            let f = self.start();
            if !self.expect(SyntaxKind::IDENT) {
                self.abandon(f);
                self.bump();
                continue;
            }
            if self.eat(SyntaxKind::COLON) {
                self.parse_expr();
            }
            self.complete(f, SyntaxKind::RECORD_FIELD);
            if !self.eat(SyntaxKind::COMMA) {
                break;
            }
        }
        self.expect(SyntaxKind::R_BRACE);
        self.complete(m, SyntaxKind::RECORD_EXPR)
    }

    fn parse_if_expr(&mut self) -> CompletedMarker {
        let m = self.start();
        self.eat(SyntaxKind::KW_COMPTIME);
        self.expect(SyntaxKind::KW_IF);
        self.parse_expr();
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
        self.bump(); // `match`
        self.parse_expr();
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
        self.bump(); // `try`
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
        if self.eat(SyntaxKind::KW_IF) {
            self.parse_expr();
        }
        self.expect(SyntaxKind::FAT_ARROW);
        let is_block = self.at(SyntaxKind::L_BRACE) && !self.is_record_literal_start();
        self.parse_expr();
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
        while !self.at(SyntaxKind::R_PAREN) && !self.at_eof() {
            let p = self.start();
            if !self.expect(SyntaxKind::IDENT) {
                self.abandon(p);
                self.bump();
                continue;
            }
            if self.eat(SyntaxKind::COLON) {
                self.parse_type();
            }
            self.complete(p, SyntaxKind::CLOSURE_PARAM);
            if !self.eat(SyntaxKind::COMMA) {
                break;
            }
        }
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
        while !self.at(SyntaxKind::R_PAREN) && !self.at_eof() {
            let before = self.pos;
            self.parse_expr();
            if !self.eat(SyntaxKind::COMMA) {
                break;
            }
            if self.pos == before {
                self.bump();
            }
        }
        self.expect(SyntaxKind::R_PAREN);
        self.complete(m, SyntaxKind::ARG_LIST);
    }
}
