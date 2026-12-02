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
        let params = self.start();
        self.expect(SyntaxKind::L_PAREN);
        self.parse_delimited(SyntaxKind::R_PAREN, SyntaxKind::COMMA, |p| {
            let before = p.pos;
            p.parse_type();
            p.pos > before
        });
        self.expect(SyntaxKind::R_PAREN);
        self.complete(params, SyntaxKind::FN_PARAM_TYPES);
        self.expect(SyntaxKind::ARROW);
        self.parse_type();
        if self.at(SyntaxKind::BANG) {
            self.parse_effect_clause();
        }
        self.complete(m, SyntaxKind::FN_TYPE);
    }

    fn parse_paren_or_fn_or_tuple_type(&mut self) {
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
        self.bump();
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
        self.bump();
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
        self.bump();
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
        self.parse_delimited(SyntaxKind::GT, SyntaxKind::COMMA, |p| {
            let arg = p.start();
            if p.eat(SyntaxKind::DOT2) {
                p.expect(SyntaxKind::IDENT);
            } else {
                let before = p.pos;
                p.parse_type();
                if p.pos == before {
                    p.abandon(arg);
                    return false;
                }
            }
            p.complete(arg, SyntaxKind::TYPE_ARG);
            true
        });
        self.expect(SyntaxKind::GT);
        self.complete(m, SyntaxKind::TYPE_ARGS);
    }

    pub(super) fn parse_effect_clause(&mut self) {
        let m = self.start();
        self.expect(SyntaxKind::BANG);
        self.expect(SyntaxKind::L_BRACE);
        self.parse_delimited(SyntaxKind::R_BRACE, SyntaxKind::COMMA, |p| {
            let item = p.start();
            if p.eat(SyntaxKind::DOT2) {
                p.expect(SyntaxKind::IDENT);
            } else if p.at(SyntaxKind::IDENT) {
                let is_known = p.at_contextual_kw("Ask") || p.at_contextual_kw("Throw");
                let name = p.nth_text(0);
                if !is_known {
                    p.error_at_current(
                        ErrorCode::E0104,
                        format!(
                            "unknown effect `{name}`; expected `Ask<...>`, `Throw<...>`, or `..E`"
                        ),
                    );
                }
                p.bump();
                if p.at(SyntaxKind::LT) {
                    p.parse_type_args();
                } else if is_known {
                    p.error_at_current(
                        ErrorCode::E0104,
                        format!("effect `{name}` requires a type argument, e.g. `{name}<...>`"),
                    );
                }
            } else {
                p.abandon(item);
                p.error_at_current(
                    ErrorCode::E0104,
                    "expected `Ask<...>`, `Throw<...>`, or `..E`",
                );
                return false;
            }
            p.complete(item, SyntaxKind::EFFECT_ITEM);
            true
        });
        self.expect(SyntaxKind::R_BRACE);
        self.complete(m, SyntaxKind::EFFECT_CLAUSE);
    }
}
