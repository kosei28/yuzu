//! Pattern parsing (`_`, literals, identifiers, variants, tuples, records, OR patterns).

use yuzu_diagnostics::ErrorCode;

use crate::SyntaxKind;

use super::Parser;
use super::event::CompletedMarker;

impl Parser<'_> {
    pub(super) fn parse_pat(&mut self) -> Option<CompletedMarker> {
        let mut lhs = self.parse_atom_pat()?;
        if self.at(SyntaxKind::PIPE) {
            let m = self.precede(lhs);
            while self.eat(SyntaxKind::PIPE) {
                self.parse_atom_pat();
            }
            lhs = self.complete(m, SyntaxKind::OR_PAT);
        }
        Some(lhs)
    }

    fn parse_atom_pat(&mut self) -> Option<CompletedMarker> {
        match self.current() {
            SyntaxKind::UNDERSCORE => {
                let m = self.start();
                self.bump();
                Some(self.complete(m, SyntaxKind::WILDCARD_PAT))
            }
            SyntaxKind::KW_TRUE
            | SyntaxKind::KW_FALSE
            | SyntaxKind::INT_LIT
            | SyntaxKind::FLOAT_LIT
            | SyntaxKind::BIGINT_LIT
            | SyntaxKind::STRING_LIT => {
                let m = self.start();
                self.bump();
                Some(self.complete(m, SyntaxKind::LITERAL_PAT))
            }
            SyntaxKind::MINUS
                if matches!(
                    self.nth(1),
                    SyntaxKind::INT_LIT | SyntaxKind::FLOAT_LIT | SyntaxKind::BIGINT_LIT
                ) =>
            {
                let m = self.start();
                self.bump();
                self.bump();
                Some(self.complete(m, SyntaxKind::LITERAL_PAT))
            }
            SyntaxKind::IDENT => {
                let m = self.start();
                self.bump();
                Some(self.complete(m, SyntaxKind::IDENT_PAT))
            }
            SyntaxKind::VARIANT_TAG => {
                let m = self.start();
                self.bump();
                if self.eat(SyntaxKind::L_PAREN) {
                    self.parse_pat();
                    self.expect(SyntaxKind::R_PAREN);
                }
                Some(self.complete(m, SyntaxKind::VARIANT_PAT))
            }
            SyntaxKind::L_PAREN => {
                let m = self.start();
                self.bump();
                if self.eat(SyntaxKind::R_PAREN) {
                    return Some(self.complete(m, SyntaxKind::LITERAL_PAT));
                }
                self.parse_pat();
                let mut saw_comma = false;
                let mut count = 1usize;
                while self.eat(SyntaxKind::COMMA) {
                    saw_comma = true;
                    if self.at(SyntaxKind::R_PAREN) {
                        break;
                    }
                    self.parse_pat();
                    count += 1;
                }
                if saw_comma && count == 1 {
                    self.error_at_current(
                        ErrorCode::E0104,
                        "1-element tuple pattern is not supported in Yuzu; tuples require at least 2 elements",
                    );
                }
                self.expect(SyntaxKind::R_PAREN);
                Some(self.complete(m, SyntaxKind::TUPLE_PAT))
            }
            SyntaxKind::L_BRACE => {
                let m = self.start();
                self.bump();
                while !self.at(SyntaxKind::R_BRACE) && !self.at_eof() {
                    if self.eat(SyntaxKind::DOT2) {
                        self.eat(SyntaxKind::COMMA);
                        break;
                    }
                    let fp = self.start();
                    if !self.expect(SyntaxKind::IDENT) {
                        self.abandon(fp);
                        self.bump();
                        continue;
                    }
                    if self.eat(SyntaxKind::COLON) {
                        self.parse_pat();
                    }
                    self.complete(fp, SyntaxKind::FIELD_PAT);
                    if !self.eat(SyntaxKind::COMMA) {
                        break;
                    }
                }
                self.expect(SyntaxKind::R_BRACE);
                Some(self.complete(m, SyntaxKind::RECORD_PAT))
            }
            _ => {
                self.error_at_current(ErrorCode::E0104, "expected pattern");
                None
            }
        }
    }
}
