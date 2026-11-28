//! Top-level and module item parsing (`mod`, `type`, `opaque`, `const`, `use`, `extern`, `fn`).

use yuzu_diagnostics::ErrorCode;

use crate::SyntaxKind;

use super::Parser;

impl Parser<'_> {
    pub(super) fn parse_item(&mut self) {
        let m = self.start();
        let has_pub = self.eat(SyntaxKind::KW_PUB);

        match self.current() {
            SyntaxKind::KW_MOD => {
                self.bump();
                self.expect(SyntaxKind::IDENT);
                self.expect(SyntaxKind::L_BRACE);
                while !self.at(SyntaxKind::R_BRACE) && !self.at_eof() {
                    let before = self.pos;
                    self.parse_item();
                    if self.pos == before {
                        let err = self.start();
                        self.error_at_current(ErrorCode::E0104, "unexpected token inside `mod`");
                        self.bump();
                        self.complete(err, SyntaxKind::ERROR_NODE);
                    }
                }
                self.expect(SyntaxKind::R_BRACE);
                self.complete(m, SyntaxKind::MOD_DECL);
            }
            SyntaxKind::KW_TYPE => {
                self.bump();
                self.expect(SyntaxKind::IDENT);
                if self.at(SyntaxKind::LT) {
                    self.parse_type_params();
                }
                self.expect(SyntaxKind::EQ);
                self.parse_type();
                self.expect(SyntaxKind::SEMI);
                self.complete(m, SyntaxKind::TYPE_DECL);
            }
            SyntaxKind::KW_OPAQUE => {
                self.bump();
                self.expect(SyntaxKind::KW_TYPE);
                self.expect(SyntaxKind::IDENT);
                if self.at(SyntaxKind::LT) {
                    self.parse_type_params();
                }
                self.expect(SyntaxKind::EQ);
                self.parse_type();
                self.expect(SyntaxKind::SEMI);
                self.complete(m, SyntaxKind::OPAQUE_DECL);
            }
            SyntaxKind::KW_CONST => {
                self.bump();
                self.expect(SyntaxKind::IDENT);
                self.expect(SyntaxKind::COLON);
                self.parse_type();
                self.expect(SyntaxKind::EQ);
                self.parse_expr();
                self.expect(SyntaxKind::SEMI);
                self.complete(m, SyntaxKind::CONST_DECL);
            }
            SyntaxKind::KW_FROM => {
                self.bump();
                self.expect(SyntaxKind::STRING_LIT);
                if self.at(SyntaxKind::KW_EXTERN) && !has_pub {
                    self.bump();
                    self.expect(SyntaxKind::L_BRACE);
                    while !self.at(SyntaxKind::R_BRACE) && !self.at_eof() {
                        let before = self.pos;
                        self.parse_extern_fn();
                        if self.pos == before {
                            self.error_at_current(
                                ErrorCode::E0104,
                                "unexpected token inside `extern` block",
                            );
                            self.bump();
                        }
                    }
                    self.expect(SyntaxKind::R_BRACE);
                    self.complete(m, SyntaxKind::EXTERN_BLOCK);
                } else {
                    self.expect(SyntaxKind::KW_USE);
                    self.parse_use_tree();
                    self.expect(SyntaxKind::SEMI);
                    self.complete(m, SyntaxKind::USE_DECL);
                }
            }
            SyntaxKind::KW_USE => {
                self.bump();
                self.parse_use_tree();
                self.expect(SyntaxKind::SEMI);
                self.complete(m, SyntaxKind::USE_DECL);
            }
            SyntaxKind::KW_EXTERN => {
                self.bump();
                self.expect(SyntaxKind::KW_TYPE);
                self.expect(SyntaxKind::IDENT);
                if self.at(SyntaxKind::LT) {
                    self.parse_type_params();
                }
                self.expect(SyntaxKind::SEMI);
                self.complete(m, SyntaxKind::EXTERN_DECL);
            }
            SyntaxKind::KW_FN | SyntaxKind::KW_ASYNC | SyntaxKind::KW_COMPTIME => {
                if self.at(SyntaxKind::KW_ASYNC) || self.at(SyntaxKind::KW_COMPTIME) {
                    self.bump();
                }
                self.expect(SyntaxKind::KW_FN);
                self.expect(SyntaxKind::IDENT);
                if self.at(SyntaxKind::LT) {
                    self.parse_type_params();
                }
                self.parse_param_list();
                if self.eat(SyntaxKind::ARROW) {
                    self.parse_type();
                }
                if self.at(SyntaxKind::BANG) {
                    self.parse_effect_clause();
                }
                self.parse_block();
                self.complete(m, SyntaxKind::FN_DECL);
            }
            _ => {
                if has_pub {
                    self.error_at_current(ErrorCode::E0104, "expected declaration after `pub`");
                    self.complete(m, SyntaxKind::ERROR_NODE);
                } else {
                    self.abandon(m);
                }
            }
        }
    }

    fn parse_use_tree(&mut self) {
        let m = self.start();
        if self.eat(SyntaxKind::L_BRACE) {
            while !self.at(SyntaxKind::R_BRACE) && !self.at_eof() {
                let member = self.start();
                if !self.expect(SyntaxKind::IDENT) {
                    self.abandon(member);
                    self.bump();
                    continue;
                }
                if self.eat(SyntaxKind::KW_AS) {
                    self.expect(SyntaxKind::IDENT);
                }
                self.complete(member, SyntaxKind::USE_MEMBER);
                if !self.eat(SyntaxKind::COMMA) {
                    break;
                }
            }
            self.expect(SyntaxKind::R_BRACE);
        } else if self.eat(SyntaxKind::IDENT) {
            if self.eat(SyntaxKind::COLON2) {
                self.parse_use_tree();
            } else if self.eat(SyntaxKind::KW_AS) {
                self.expect(SyntaxKind::IDENT);
            }
        } else {
            self.error_at_current(ErrorCode::E0104, "expected identifier or `{` in `use`");
        }
        self.complete(m, SyntaxKind::USE_TREE);
    }

    fn parse_extern_fn(&mut self) {
        let m = self.start();
        self.eat(SyntaxKind::KW_PUB);
        self.eat(SyntaxKind::KW_ASYNC);
        if !self.expect(SyntaxKind::KW_FN) {
            self.abandon(m);
            return;
        }
        self.expect(SyntaxKind::IDENT);
        if self.at(SyntaxKind::LT) {
            self.parse_type_params();
        }
        self.parse_param_list();
        if self.eat(SyntaxKind::ARROW) {
            self.parse_type();
        }
        if self.at(SyntaxKind::BANG) {
            self.parse_effect_clause();
        }
        self.expect(SyntaxKind::SEMI);
        self.complete(m, SyntaxKind::EXTERN_FN);
    }

    pub(super) fn parse_type_params(&mut self) {
        let m = self.start();
        self.expect(SyntaxKind::LT);
        while !self.at(SyntaxKind::GT) && !self.at_eof() {
            let tp = self.start();
            if self.eat(SyntaxKind::DOT2) {
                self.expect(SyntaxKind::IDENT);
            } else if self.eat(SyntaxKind::KW_COMPTIME) {
                self.expect(SyntaxKind::IDENT);
                self.expect(SyntaxKind::COLON);
                self.expect(SyntaxKind::KW_TYPE);
            } else if !self.expect(SyntaxKind::IDENT) {
                self.abandon(tp);
                self.bump();
                continue;
            }
            self.complete(tp, SyntaxKind::TYPE_PARAM);
            if !self.eat(SyntaxKind::COMMA) {
                break;
            }
        }
        self.expect(SyntaxKind::GT);
        self.complete(m, SyntaxKind::TYPE_PARAMS);
    }

    fn parse_param_list(&mut self) {
        let m = self.start();
        self.expect(SyntaxKind::L_PAREN);
        while !self.at(SyntaxKind::R_PAREN) && !self.at_eof() {
            let p = self.start();
            self.eat(SyntaxKind::KW_COMPTIME);
            if !self.expect(SyntaxKind::IDENT) {
                self.abandon(p);
                self.bump();
                continue;
            }
            self.expect(SyntaxKind::COLON);
            self.parse_type();
            self.complete(p, SyntaxKind::PARAM);
            if !self.eat(SyntaxKind::COMMA) {
                break;
            }
        }
        self.expect(SyntaxKind::R_PAREN);
        self.complete(m, SyntaxKind::PARAM_LIST);
    }
}
