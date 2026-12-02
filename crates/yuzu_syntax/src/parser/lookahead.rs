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

    /// True if current position begins a closure `[async] (params) [-> T [! { ... }]] (=> | {)`.
    pub(super) fn is_closure_start(&self) -> bool {
        let mut i = if self.at(SyntaxKind::KW_ASYNC) {
            if self.nth(1) != SyntaxKind::L_PAREN {
                return false;
            }
            2usize
        } else if self.at(SyntaxKind::L_PAREN) {
            1usize
        } else {
            return false;
        };

        let mut depth = 1u32;
        let mut valid_params = true;
        let mut expect_param_ident = true;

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
            SyntaxKind::L_BRACE => self.restrictions.allow_brace_closure,
            SyntaxKind::ARROW => {
                // `(...) -> T` is unambiguously closure syntax, except when both closure forms
                // are forbidden (never currently true); scan past return type & optional effects
                // to verify the body delimiter respects current restrictions.
                let Some(after_ret) = self.scan_closure_return_header(i + 1) else {
                    return true;
                };
                match self.nth(after_ret) {
                    SyntaxKind::FAT_ARROW => self.restrictions.allow_fat_arrow_closure,
                    SyntaxKind::L_BRACE => self.restrictions.allow_brace_closure,
                    _ => true,
                }
            }
            _ => false,
        }
    }

    fn scan_closure_return_header(&self, mut i: usize) -> Option<usize> {
        let mut p_depth = 0u32;
        let mut b_depth = 0u32;
        let mut k_depth = 0u32;
        let mut a_depth = 0u32;
        loop {
            let is_top = p_depth == 0 && b_depth == 0 && k_depth == 0 && a_depth == 0;
            match self.nth(i) {
                SyntaxKind::EOF | SyntaxKind::SEMI => return None,
                SyntaxKind::FAT_ARROW if is_top => return Some(i),
                SyntaxKind::BANG if is_top && self.nth(i + 1) == SyntaxKind::L_BRACE => {
                    // Skip `! { ... }` effect clause attached to the return type.
                    i += 2;
                    let mut eff_brace = 1u32;
                    while eff_brace > 0 {
                        match self.nth(i) {
                            SyntaxKind::EOF => return None,
                            SyntaxKind::L_BRACE => eff_brace += 1,
                            SyntaxKind::R_BRACE => eff_brace -= 1,
                            _ => {}
                        }
                        i += 1;
                    }
                    return Some(i);
                }
                SyntaxKind::L_BRACE if is_top => {
                    // `{` after a type is the closure body unless it starts a record return type
                    // (which is immediately after `->`).
                    if self.nth(i.saturating_sub(1)) != SyntaxKind::ARROW {
                        return Some(i);
                    }
                    b_depth += 1;
                }
                SyntaxKind::L_PAREN => p_depth += 1,
                SyntaxKind::R_PAREN => p_depth = p_depth.checked_sub(1)?,
                SyntaxKind::L_BRACE => b_depth += 1,
                SyntaxKind::R_BRACE => b_depth = b_depth.checked_sub(1)?,
                SyntaxKind::L_BRACKET => k_depth += 1,
                SyntaxKind::R_BRACKET => k_depth = k_depth.checked_sub(1)?,
                SyntaxKind::LT => a_depth += 1,
                SyntaxKind::GT => a_depth = a_depth.checked_sub(1)?,
                _ => {}
            }
            i += 1;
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
