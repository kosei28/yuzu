//! Hand-written single-pass UTF-8 lexer for Yuzu.

use yuzu_base::{FileId, Span, TextRange, TextSize};
use yuzu_diagnostics::{Diagnostic, ErrorCode};

use crate::SyntaxKind;

/// Single lexical token emitted by [`lex`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: SyntaxKind,
    pub len: TextSize,
}

/// Output of lexing a source string.
#[derive(Clone, Debug)]
pub struct LexOutput {
    pub tokens: Vec<Token>,
    pub diagnostics: Vec<Diagnostic>,
}

/// Lex `input` into a lossless token stream whose lengths sum to `input.len()`.
#[must_use]
pub fn lex(file_id: FileId, input: &str) -> LexOutput {
    let mut lexer = Lexer {
        file_id,
        input,
        pos: 0,
        tokens: Vec::new(),
        diagnostics: Vec::new(),
    };
    lexer.run();
    LexOutput {
        tokens: lexer.tokens,
        diagnostics: lexer.diagnostics,
    }
}

struct Lexer<'a> {
    file_id: FileId,
    input: &'a str,
    pos: usize,
    tokens: Vec<Token>,
    diagnostics: Vec<Diagnostic>,
}

impl<'a> Lexer<'a> {
    fn remaining(&self) -> &'a str {
        &self.input[self.pos..]
    }

    fn peek(&self) -> Option<char> {
        self.remaining().chars().next()
    }

    fn peek_second(&self) -> Option<char> {
        let mut chars = self.remaining().chars();
        chars.next()?;
        chars.next()
    }

    fn bump(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.pos += ch.len_utf8();
        Some(ch)
    }

    fn bump_while(&mut self, mut pred: impl FnMut(char) -> bool) {
        while let Some(ch) = self.peek() {
            if pred(ch) {
                self.pos += ch.len_utf8();
            } else {
                break;
            }
        }
    }

    fn span(&self, start: usize, end: usize) -> Span {
        let s = u32::try_from(start).unwrap_or(u32::MAX);
        let e = u32::try_from(end).unwrap_or(u32::MAX);
        Span::new(self.file_id, TextRange::new(s.into(), e.into()))
    }

    fn emit(&mut self, kind: SyntaxKind, start: usize) {
        let len = u32::try_from(self.pos - start).unwrap_or(u32::MAX);
        self.tokens.push(Token {
            kind,
            len: TextSize::from(len),
        });
    }

    fn run(&mut self) {
        while let Some(ch) = self.peek() {
            let start = self.pos;
            match ch {
                c if c.is_whitespace() => {
                    self.bump_while(char::is_whitespace);
                    self.emit(SyntaxKind::WHITESPACE, start);
                }
                '/' if self.peek_second() == Some('/') => {
                    self.lex_line_comment(start);
                }
                '/' if self.peek_second() == Some('*') => {
                    self.lex_block_comment(start);
                }
                '"' => self.lex_string(start),
                '#' => self.lex_variant_tag(start),
                '0'..='9' => self.lex_number(start),
                c if is_ident_start(c) => self.lex_ident_or_keyword(start),
                _ => self.lex_punct(start),
            }
        }
    }

    fn lex_line_comment(&mut self, start: usize) {
        self.bump_while(|c| c != '\n');
        let text = &self.input[start..self.pos];
        let kind = if text.starts_with("///") && !text.starts_with("////") {
            SyntaxKind::DOC_COMMENT
        } else {
            SyntaxKind::LINE_COMMENT
        };
        self.emit(kind, start);
    }

    fn lex_block_comment(&mut self, start: usize) {
        // Consume initial `/*`
        self.bump();
        self.bump();
        let mut depth: u32 = 1;
        while depth > 0 {
            match (self.peek(), self.peek_second()) {
                (Some('/'), Some('*')) => {
                    self.bump();
                    self.bump();
                    depth += 1;
                }
                (Some('*'), Some('/')) => {
                    self.bump();
                    self.bump();
                    depth -= 1;
                }
                (Some(_), _) => {
                    self.bump();
                }
                (None, _) => {
                    self.diagnostics.push(
                        Diagnostic::error(ErrorCode::E0101, "unterminated block comment")
                            .with_primary_label(
                                self.span(start, self.pos),
                                "block comment starts here and is never closed",
                            ),
                    );
                    break;
                }
            }
        }
        self.emit(SyntaxKind::BLOCK_COMMENT, start);
    }

    fn lex_string(&mut self, start: usize) {
        self.bump(); // opening `"`
        let mut terminated = false;
        while let Some(ch) = self.bump() {
            match ch {
                '\\' => {
                    // Consume escaped character (detailed escape validation happens in HIR)
                    self.bump();
                }
                '"' => {
                    terminated = true;
                    break;
                }
                _ => {}
            }
        }
        if !terminated {
            self.diagnostics.push(
                Diagnostic::error(ErrorCode::E0102, "unterminated string literal")
                    .with_primary_label(self.span(start, self.pos), "string literal is not closed"),
            );
        }
        self.emit(SyntaxKind::STRING_LIT, start);
    }

    fn lex_variant_tag(&mut self, start: usize) {
        self.bump(); // `#`
        if self.peek().is_some_and(is_ident_start) {
            self.bump_while(is_ident_continue);
            self.emit(SyntaxKind::VARIANT_TAG, start);
        } else {
            self.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0100,
                    "expected identifier immediately after `#` for variant tag",
                )
                .with_primary_label(self.span(start, self.pos), "invalid variant tag"),
            );
            self.emit(SyntaxKind::ERROR, start);
        }
    }

    fn lex_number(&mut self, start: usize) {
        // Hexadecimal integer `0x...`
        if self.peek() == Some('0') && matches!(self.peek_second(), Some('x' | 'X')) {
            self.bump();
            self.bump();
            let mut has_hex_digit = false;
            while let Some(c) = self.peek() {
                if c.is_ascii_hexdigit() {
                    has_hex_digit = true;
                    self.bump();
                } else if c == '_' {
                    self.bump();
                } else {
                    break;
                }
            }
            if !has_hex_digit {
                self.diagnostics.push(
                    Diagnostic::error(ErrorCode::E0100, "expected hexadecimal digits after `0x`")
                        .with_primary_label(self.span(start, self.pos), "invalid hex literal"),
                );
                self.emit(SyntaxKind::ERROR, start);
                return;
            }
            if self.peek() == Some('n') {
                self.bump();
                self.emit(SyntaxKind::BIGINT_LIT, start);
            } else {
                self.emit(SyntaxKind::INT_LIT, start);
            }
            return;
        }

        self.bump_while(|c| c.is_ascii_digit() || c == '_');

        // Fractional part: only consume `.` if followed by an ASCII digit
        let mut is_float = false;
        if self.peek() == Some('.') && self.peek_second().is_some_and(|c| c.is_ascii_digit()) {
            is_float = true;
            self.bump(); // `.`
            self.bump_while(|c| c.is_ascii_digit() || c == '_');
        }

        // Exponent part `e`/`E`
        if matches!(self.peek(), Some('e' | 'E')) {
            is_float = true;
            self.bump();
            if matches!(self.peek(), Some('+' | '-')) {
                self.bump();
            }
            let mut has_exp_digit = false;
            while let Some(c) = self.peek() {
                if c.is_ascii_digit() {
                    has_exp_digit = true;
                    self.bump();
                } else if c == '_' {
                    self.bump();
                } else {
                    break;
                }
            }
            if !has_exp_digit {
                self.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0100,
                        "expected exponent digits in float literal",
                    )
                    .with_primary_label(self.span(start, self.pos), "invalid float literal"),
                );
                self.emit(SyntaxKind::ERROR, start);
                return;
            }
        }

        if !is_float && self.peek() == Some('n') {
            self.bump();
            self.emit(SyntaxKind::BIGINT_LIT, start);
        } else if is_float {
            self.emit(SyntaxKind::FLOAT_LIT, start);
        } else {
            self.emit(SyntaxKind::INT_LIT, start);
        }
    }

    fn lex_ident_or_keyword(&mut self, start: usize) {
        self.bump_while(is_ident_continue);
        let text = &self.input[start..self.pos];
        let kind = SyntaxKind::from_keyword(text).unwrap_or(SyntaxKind::IDENT);
        self.emit(kind, start);
    }

    fn lex_punct(&mut self, start: usize) {
        let rem = self.remaining();
        let (kind, len) = if rem.starts_with("...") {
            (SyntaxKind::DOT3, 3)
        } else if rem.starts_with("..") {
            (SyntaxKind::DOT2, 2)
        } else if rem.starts_with("::") {
            (SyntaxKind::COLON2, 2)
        } else if rem.starts_with("->") {
            (SyntaxKind::ARROW, 2)
        } else if rem.starts_with("=>") {
            (SyntaxKind::FAT_ARROW, 2)
        } else if rem.starts_with("|>") {
            (SyntaxKind::PIPE_GT, 2)
        } else if rem.starts_with("||") {
            (SyntaxKind::PIPE2, 2)
        } else if rem.starts_with("&&") {
            (SyntaxKind::AMP2, 2)
        } else if rem.starts_with("==") {
            (SyntaxKind::EQ2, 2)
        } else if rem.starts_with("!=") {
            (SyntaxKind::BANG_EQ, 2)
        } else if rem.starts_with("<=") {
            (SyntaxKind::LT_EQ, 2)
        } else if rem.starts_with(">=") {
            (SyntaxKind::GT_EQ, 2)
        } else if rem.starts_with("++") {
            (SyntaxKind::PLUS2, 2)
        } else {
            let Some(ch) = self.bump() else {
                return;
            };
            let kind = match ch {
                '(' => SyntaxKind::L_PAREN,
                ')' => SyntaxKind::R_PAREN,
                '{' => SyntaxKind::L_BRACE,
                '}' => SyntaxKind::R_BRACE,
                '[' => SyntaxKind::L_BRACKET,
                ']' => SyntaxKind::R_BRACKET,
                ',' => SyntaxKind::COMMA,
                ';' => SyntaxKind::SEMI,
                ':' => SyntaxKind::COLON,
                '.' => SyntaxKind::DOT,
                '|' => SyntaxKind::PIPE,
                '!' => SyntaxKind::BANG,
                '=' => SyntaxKind::EQ,
                '<' => SyntaxKind::LT,
                '>' => SyntaxKind::GT,
                '+' => SyntaxKind::PLUS,
                '-' => SyntaxKind::MINUS,
                '*' => SyntaxKind::STAR,
                '/' => SyntaxKind::SLASH,
                other => {
                    self.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0100,
                            format!("unexpected character `{other}`"),
                        )
                        .with_primary_label(self.span(start, self.pos), "unexpected token"),
                    );
                    SyntaxKind::ERROR
                }
            };
            self.emit(kind, start);
            return;
        };
        self.pos += len;
        self.emit(kind, start);
    }
}

fn is_ident_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}

fn is_ident_continue(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lexes_nested_comments_doc_comments_tags_and_numbers() {
        let src = "/// doc\n//// regular\n/* outer /* inner */ end */\n#Some(42, 0xff, 3.14e-2, 9007199254740993n)";
        let out = lex(FileId::new(0), src);
        assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);

        let total_len: usize = out.tokens.iter().map(|t| usize::from(t.len)).sum();
        assert_eq!(total_len, src.len());

        let kinds: Vec<SyntaxKind> = out
            .tokens
            .iter()
            .map(|t| t.kind)
            .filter(|k| *k != SyntaxKind::WHITESPACE)
            .collect();
        assert_eq!(
            kinds,
            vec![
                SyntaxKind::DOC_COMMENT,
                SyntaxKind::LINE_COMMENT,
                SyntaxKind::BLOCK_COMMENT,
                SyntaxKind::VARIANT_TAG,
                SyntaxKind::L_PAREN,
                SyntaxKind::INT_LIT,
                SyntaxKind::COMMA,
                SyntaxKind::INT_LIT,
                SyntaxKind::COMMA,
                SyntaxKind::FLOAT_LIT,
                SyntaxKind::COMMA,
                SyntaxKind::BIGINT_LIT,
                SyntaxKind::R_PAREN,
            ]
        );
    }

    #[test]
    fn self_and_super_are_plain_identifiers() {
        let out = lex(FileId::new(0), "self super");
        assert!(out.diagnostics.is_empty());
        let kinds: Vec<SyntaxKind> = out
            .tokens
            .iter()
            .filter(|t| !t.kind.is_trivia())
            .map(|t| t.kind)
            .collect();
        assert_eq!(kinds, vec![SyntaxKind::IDENT, SyntaxKind::IDENT]);
    }

    #[test]
    fn reports_unterminated_block_comment_without_panicking() {
        let out = lex(FileId::new(0), "/* a /* b */");
        assert_eq!(out.diagnostics.len(), 1);
        assert_eq!(out.diagnostics[0].code, ErrorCode::E0101);
    }
}
