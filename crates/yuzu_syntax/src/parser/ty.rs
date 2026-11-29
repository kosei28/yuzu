//! Type expression and effect clause parsing.

use yuzu_diagnostics::ErrorCode;

use crate::SyntaxKind;

use super::Parser;

impl Parser<'_> {
    pub(super) fn parse_type(&mut self) {
        match self.current() {
            SyntaxKind::IDENT => {
                let m = self.start();
                self.bump();
                while self.eat(SyntaxKind::COLON2) {
                    self.expect(SyntaxKind::IDENT);
                }
                if self.at(SyntaxKind::LT) {
                    self.parse_type_args();
                }
                self.complete(m, SyntaxKind::PATH_TYPE);
            }
            SyntaxKind::KW_ASYNC => {
                self.parse_fn_type();
            }
            SyntaxKind::L_PAREN => {
                self.parse_paren_or_fn_or_tuple_type();
            }
            SyntaxKind::L_BRACE => {
                self.parse_record_type();
            }
            SyntaxKind::L_BRACKET => {
                self.parse_variant_type();
            }
            _ => {
                let m = self.start();
                self.error_at_current(ErrorCode::E0104, "expected type expression");
                self.complete(m, SyntaxKind::ERROR_NODE);
            }
        }
    }

    fn parse_fn_type(&mut self) {
        let m = self.start();
        self.eat(SyntaxKind::KW_ASYNC);
        self.expect(SyntaxKind::L_PAREN);
        while !self.at(SyntaxKind::R_PAREN) && !self.at_eof() {
            let before = self.pos;
            self.parse_type();
            if !self.eat(SyntaxKind::COMMA) {
                break;
            }
            if self.pos == before {
                self.bump();
            }
        }
        self.expect(SyntaxKind::R_PAREN);
        self.expect(SyntaxKind::ARROW);
        self.parse_type();
        if self.at(SyntaxKind::BANG) {
            self.parse_effect_clause();
        }
        self.complete(m, SyntaxKind::FN_TYPE);
    }

    fn parse_paren_or_fn_or_tuple_type(&mut self) {
        // Check if `(...)` is followed by `->` (function type)
        let mut i = 1usize;
        let mut depth = 1u32;
        while depth > 0 {
            match self.nth(i) {
                SyntaxKind::EOF => break,
                SyntaxKind::L_PAREN => depth += 1,
                SyntaxKind::R_PAREN => depth -= 1,
                _ => {}
            }
            i += 1;
        }
        if self.nth(i) == SyntaxKind::ARROW {
            self.parse_fn_type();
            return;
        }

        let m = self.start();
        self.bump(); // `(`
        if self.eat(SyntaxKind::R_PAREN) {
            self.complete(m, SyntaxKind::UNIT_TYPE);
            return;
        }
        self.parse_type();
        let mut count = 1usize;
        while self.eat(SyntaxKind::COMMA) {
            if self.at(SyntaxKind::R_PAREN) {
                break;
            }
            self.parse_type();
            count += 1;
        }
        self.expect(SyntaxKind::R_PAREN);
        if count < 2 {
            self.error_at_current(ErrorCode::E0104, "tuple types require at least 2 elements");
        }
        self.complete(m, SyntaxKind::TUPLE_TYPE);
    }

    fn parse_record_type(&mut self) {
        let m = self.start();
        self.bump(); // `{`
        while !self.at(SyntaxKind::R_BRACE) && !self.at_eof() {
            if self.at(SyntaxKind::DOT2) {
                let tail = self.start();
                self.bump();
                self.expect(SyntaxKind::IDENT);
                self.complete(tail, SyntaxKind::ROW_TAIL_TYPE);
                self.eat(SyntaxKind::COMMA);
                break;
            }
            let field = self.start();
            if !self.expect(SyntaxKind::IDENT) {
                self.abandon(field);
                self.bump();
                continue;
            }
            self.expect(SyntaxKind::COLON);
            self.parse_type();
            self.complete(field, SyntaxKind::FIELD_TYPE);
            if !self.eat(SyntaxKind::COMMA) {
                break;
            }
        }
        self.expect(SyntaxKind::R_BRACE);
        self.complete(m, SyntaxKind::RECORD_TYPE);
    }

    fn parse_variant_type(&mut self) {
        let m = self.start();
        self.bump(); // `[`
        self.eat(SyntaxKind::PIPE);
        while !self.at(SyntaxKind::R_BRACKET) && !self.at_eof() {
            if self.at(SyntaxKind::DOT2) {
                let tail = self.start();
                self.bump();
                self.expect(SyntaxKind::IDENT);
                self.complete(tail, SyntaxKind::ROW_TAIL_TYPE);
                break;
            }
            let case = self.start();
            if !self.expect(SyntaxKind::VARIANT_TAG) {
                self.abandon(case);
                self.bump();
                continue;
            }
            if self.eat(SyntaxKind::L_PAREN) {
                self.parse_type();
                self.expect(SyntaxKind::R_PAREN);
            }
            self.complete(case, SyntaxKind::VARIANT_CASE);
            if !self.eat(SyntaxKind::PIPE) {
                break;
            }
        }
        self.expect(SyntaxKind::R_BRACKET);
        self.complete(m, SyntaxKind::VARIANT_TYPE);
    }

    pub(super) fn parse_type_args(&mut self) {
        let m = self.start();
        self.expect(SyntaxKind::LT);
        while !self.at(SyntaxKind::GT) && !self.at_eof() {
            let arg = self.start();
            if self.eat(SyntaxKind::DOT2) {
                self.expect(SyntaxKind::IDENT);
            } else {
                let before = self.pos;
                self.parse_type();
                if self.pos == before {
                    self.abandon(arg);
                    self.bump();
                    continue;
                }
            }
            self.complete(arg, SyntaxKind::TYPE_ARG);
            if !self.eat(SyntaxKind::COMMA) {
                break;
            }
        }
        self.expect(SyntaxKind::GT);
        self.complete(m, SyntaxKind::TYPE_ARGS);
    }

    pub(super) fn parse_effect_clause(&mut self) {
        let m = self.start();
        self.expect(SyntaxKind::BANG);
        self.expect(SyntaxKind::L_BRACE);
        while !self.at(SyntaxKind::R_BRACE) && !self.at_eof() {
            let item = self.start();
            if self.eat(SyntaxKind::DOT2) {
                self.expect(SyntaxKind::IDENT);
            } else if self.at(SyntaxKind::IDENT) {
                let name = self.nth_text(0).to_owned();
                let is_known = name == "Ask" || name == "Throw";
                if !is_known {
                    self.error_at_current(
                        ErrorCode::E0104,
                        format!(
                            "unknown effect `{name}`; expected `Ask<...>`, `Throw<...>`, or `..E`"
                        ),
                    );
                }
                self.bump();
                if self.at(SyntaxKind::LT) {
                    self.parse_type_args();
                } else if is_known {
                    self.error_at_current(
                        ErrorCode::E0104,
                        format!("effect `{name}` requires a type argument, e.g. `{name}<...>`"),
                    );
                }
            } else {
                self.abandon(item);
                self.error_at_current(
                    ErrorCode::E0104,
                    "expected `Ask<...>`, `Throw<...>`, or `..E`",
                );
                self.bump();
                continue;
            }
            self.complete(item, SyntaxKind::EFFECT_ITEM);
            if !self.eat(SyntaxKind::COMMA) {
                break;
            }
        }
        self.expect(SyntaxKind::R_BRACE);
        self.complete(m, SyntaxKind::EFFECT_CLAUSE);
    }
}
