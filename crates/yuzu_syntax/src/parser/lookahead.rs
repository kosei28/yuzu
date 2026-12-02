//! Speculative lookahead predicates for disambiguating Yuzu surface syntax.

use crate::SyntaxKind;

use super::Parser;

impl Parser<'_> {
    /// True if `<` at current position starts a balanced `<TypeArgs>(` call without
    /// intervening whitespace before `<` or `(`.
    pub(super) fn is_type_arg_list_before_call(&self) -> bool {
        if !self.at(SyntaxKind::LT) || self.has_trivia_before(0) {
            return false;
        }
        let mut i = 1usize;
        let mut angle_depth = 1u32;
        let mut paren_depth = 0u32;
        let mut brace_depth = 0u32;
        let mut bracket_depth = 0u32;

        loop {
            match self.nth(i) {
                SyntaxKind::EOF | SyntaxKind::SEMI => return false,
                SyntaxKind::LT => angle_depth += 1,
                SyntaxKind::GT => {
                    angle_depth -= 1;
                    if angle_depth == 0 {
                        return i > 1
                            && paren_depth == 0
                            && brace_depth == 0
                            && bracket_depth == 0
                            && self.nth(i + 1) == SyntaxKind::L_PAREN
                            && !self.has_trivia_before(i + 1);
                    }
                }
                SyntaxKind::L_PAREN => paren_depth += 1,
                SyntaxKind::R_PAREN => {
                    if paren_depth == 0 {
                        return false;
                    }
                    paren_depth -= 1;
                }
                SyntaxKind::L_BRACE => brace_depth += 1,
                SyntaxKind::R_BRACE => {
                    if brace_depth == 0 {
                        return false;
                    }
                    brace_depth -= 1;
                }
                SyntaxKind::L_BRACKET => bracket_depth += 1,
                SyntaxKind::R_BRACKET => {
                    if bracket_depth == 0 {
                        return false;
                    }
                    bracket_depth -= 1;
                }
                // Only tokens valid at the current nesting depth inside a type argument list
                // are permitted so comparisons like `(a < b, c > (1 + 2))` never misparse.
                SyntaxKind::COLON if brace_depth > 0 => {}
                SyntaxKind::PIPE | SyntaxKind::VARIANT_TAG if bracket_depth > 0 => {}
                SyntaxKind::BANG if self.nth(i + 1) == SyntaxKind::L_BRACE => {}
                SyntaxKind::KW_ASYNC if self.nth(i + 1) == SyntaxKind::L_PAREN => {}
                SyntaxKind::IDENT
                | SyntaxKind::COMMA
                | SyntaxKind::COLON2
                | SyntaxKind::DOT2
                | SyntaxKind::ARROW => {}
                _ => return false,
            }
            i += 1;
        }
    }

    /// True if current position begins a closure `[async] (params) [-> T] [! { ... }] (=> | {)`.
    pub(super) fn is_closure_start(&self) -> bool {
        if self.at(SyntaxKind::KW_ASYNC) && self.nth(1) == SyntaxKind::L_PAREN {
            return true;
        }
        if !self.at(SyntaxKind::L_PAREN) {
            return false;
        }
        let mut i = 1usize;

        let mut depth = 1u32;
        let mut valid_params = true;
        let mut expect_param_ident = true;
        let mut has_type_annotation = false;

        while depth > 0 {
            match self.nth(i) {
                SyntaxKind::EOF => return false,
                SyntaxKind::L_PAREN => {
                    valid_params = false;
                    depth += 1;
                }
                SyntaxKind::R_PAREN => {
                    depth -= 1;
                    if depth == 0 {
                        i += 1;
                        break;
                    }
                }
                SyntaxKind::IDENT if depth == 1 && expect_param_ident => {
                    expect_param_ident = false;
                    if self.nth(i + 1) == SyntaxKind::COLON {
                        has_type_annotation = true;
                        i += 2;
                        let mut p_depth = 0u32;
                        let mut b_depth = 0u32;
                        let mut k_depth = 0u32;
                        let mut a_depth = 0u32;
                        loop {
                            let is_top =
                                p_depth == 0 && b_depth == 0 && k_depth == 0 && a_depth == 0;
                            match self.nth(i) {
                                SyntaxKind::EOF => return false,
                                SyntaxKind::L_PAREN => p_depth += 1,
                                SyntaxKind::R_PAREN => {
                                    if is_top {
                                        break;
                                    }
                                    if p_depth == 0 {
                                        return false;
                                    }
                                    p_depth -= 1;
                                }
                                SyntaxKind::L_BRACE => b_depth += 1,
                                SyntaxKind::R_BRACE => {
                                    if b_depth == 0 {
                                        return false;
                                    }
                                    b_depth -= 1;
                                }
                                SyntaxKind::L_BRACKET => k_depth += 1,
                                SyntaxKind::R_BRACKET => {
                                    if k_depth == 0 {
                                        return false;
                                    }
                                    k_depth -= 1;
                                }
                                SyntaxKind::LT => a_depth += 1,
                                SyntaxKind::GT => {
                                    if a_depth == 0 {
                                        return false;
                                    }
                                    a_depth -= 1;
                                }
                                SyntaxKind::COMMA if is_top => break,
                                _ => {}
                            }
                            i += 1;
                        }
                        continue;
                    }
                }
                SyntaxKind::COMMA if depth == 1 && !expect_param_ident => {
                    expect_param_ident = true;
                }
                _ => {
                    valid_params = false;
                }
            }
            i += 1;
        }

        if !valid_params {
            return false;
        }

        match self.nth(i) {
            SyntaxKind::FAT_ARROW => self.restrictions.allow_fat_arrow_closure,
            // Parameter type annotations (`(x: T)`) cannot appear in parenthesized expressions,
            // so `(x: T) { ... }` unambiguously starts a brace-bodied closure even in headers.
            SyntaxKind::L_BRACE => self.restrictions.allow_brace_closure || has_type_annotation,
            // `(...) -> T` and `(...) ! { ... }` cannot be parenthesized/tuple expressions.
            SyntaxKind::ARROW => true,
            SyntaxKind::BANG => self.nth(i + 1) == SyntaxKind::L_BRACE,
            _ => false,
        }
    }

    /// True if `{` in expression position starts a record literal rather than a block.
    pub(super) fn is_record_literal_start(&self) -> bool {
        if !self.at(SyntaxKind::L_BRACE) {
            return false;
        }
        match self.nth(1) {
            SyntaxKind::R_BRACE | SyntaxKind::DOT3 => true,
            SyntaxKind::IDENT => matches!(self.nth(2), SyntaxKind::COLON | SyntaxKind::COMMA),
            _ => false,
        }
    }
}
