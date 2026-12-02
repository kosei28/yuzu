//! Literal decoding, safe-integer range validation, string unescaping, and `BigInt` canonicalization.

use yuzu_base::{Span, TextRange};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_syntax::{SyntaxKind, SyntaxNode, ast};

use crate::hir::Literal;

use super::{LowerCtx, MAX_SAFE_INT};

impl LowerCtx<'_> {
    pub(super) fn lower_literal(&mut self, node: &SyntaxNode, negated: bool) -> Literal {
        let range = ast::node_range(node);
        if ast::has_token(node, SyntaxKind::KW_TRUE) {
            return Literal::Bool(true);
        }
        if ast::has_token(node, SyntaxKind::KW_FALSE) {
            return Literal::Bool(false);
        }
        if let Some(tok) = ast::first_token(node, SyntaxKind::INT_LIT) {
            let cleaned: String = tok.text().chars().filter(|&c| c != '_').collect();
            let parsed = if let Some(hex) = cleaned
                .strip_prefix("0x")
                .or_else(|| cleaned.strip_prefix("0X"))
            {
                i128::from_str_radix(hex, 16)
            } else {
                cleaned.parse::<i128>()
            };
            match parsed {
                Ok(v) => {
                    let signed = if negated { -v } else { v };
                    if (-i128::from(MAX_SAFE_INT)..=i128::from(MAX_SAFE_INT)).contains(&signed) {
                        return Literal::Int(signed as i64);
                    }
                    self.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0106,
                            format!(
                                "integer literal `{signed}` exceeds IEEE 754 safe integer range (±{MAX_SAFE_INT})"
                            ),
                        )
                        .with_primary_label(Span::new(self.file, range), "out of safe `Int` range")
                        .with_note("use a `BigInt` literal with the `n` suffix for arbitrary-precision integers"),
                    );
                    return Literal::Int(0);
                }
                Err(_) => {
                    self.diagnostics.push(
                        Diagnostic::error(ErrorCode::E0106, "invalid integer literal")
                            .with_primary_label(Span::new(self.file, range), "invalid integer"),
                    );
                    return Literal::Int(0);
                }
            }
        }
        if let Some(tok) = ast::first_token(node, SyntaxKind::FLOAT_LIT) {
            let cleaned: String = tok.text().chars().filter(|&c| c != '_').collect();
            match cleaned.parse::<f64>() {
                Ok(val) => return Literal::Float(if negated { -val } else { val }),
                Err(_) => {
                    self.diagnostics.push(
                        Diagnostic::error(ErrorCode::E0100, "invalid float literal")
                            .with_primary_label(Span::new(self.file, range), "invalid float"),
                    );
                    return Literal::Float(0.0);
                }
            }
        }
        if let Some(tok) = ast::first_token(node, SyntaxKind::BIGINT_LIT) {
            let raw: String = tok
                .text()
                .trim_end_matches('n')
                .chars()
                .filter(|&c| c != '_')
                .collect();
            match canonicalize_bigint_literal(&raw, negated) {
                Ok(canonical) => return Literal::BigInt(canonical),
                Err(()) => {
                    self.diagnostics.push(
                        Diagnostic::error(ErrorCode::E0100, "invalid `BigInt` literal")
                            .with_primary_label(Span::new(self.file, range), "invalid `BigInt`"),
                    );
                    return Literal::BigInt("0".to_owned());
                }
            }
        }
        if let Some(tok) = ast::first_token(node, SyntaxKind::STRING_LIT) {
            let decoded = self.decode_string_lit(tok.text(), ast::token_range(&tok));
            return Literal::String(decoded);
        }
        Literal::Unit
    }

    pub(super) fn decode_string_lit(&mut self, raw: &str, range: TextRange) -> String {
        let stripped = raw.strip_prefix('"').unwrap_or(raw);
        let inner = stripped.strip_suffix('"').unwrap_or(stripped);
        let mut out = String::with_capacity(inner.len());
        let mut chars = inner.chars();
        while let Some(ch) = chars.next() {
            if ch != '\\' {
                out.push(ch);
                continue;
            }
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('\\') => out.push('\\'),
                Some('"') => out.push('"'),
                Some('0') => out.push('\0'),
                Some('u') => {
                    if chars.next() == Some('{') {
                        let mut hex = String::new();
                        let mut closed = false;
                        for c in chars.by_ref() {
                            if c == '}' {
                                closed = true;
                                break;
                            }
                            hex.push(c);
                        }
                        if closed
                            && !hex.is_empty()
                            && hex.bytes().all(|b| b.is_ascii_hexdigit())
                            && let Ok(code) = u32::from_str_radix(&hex, 16)
                            && let Some(decoded) = char::from_u32(code)
                        {
                            out.push(decoded);
                            continue;
                        }
                    }
                    self.diagnostics.push(
                        Diagnostic::error(ErrorCode::E0103, "invalid unicode escape sequence")
                            .with_primary_label(Span::new(self.file, range), "invalid escape"),
                    );
                }
                Some(other) => {
                    self.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0103,
                            format!("unknown escape sequence `\\{other}`"),
                        )
                        .with_primary_label(Span::new(self.file, range), "invalid escape"),
                    );
                }
                None => {}
            }
        }
        out
    }
}

/// Convert a stripped `BigInt` literal (`0x...`, `0b...`, `0o...`, or decimal) into a canonical
/// base-10 string (`"0"`, `"16"`, `"-16"`, etc.).
pub(super) fn canonicalize_bigint_literal(raw: &str, negated: bool) -> Result<String, ()> {
    let (radix, digits) = if let Some(h) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X"))
    {
        (16u32, h)
    } else if let Some(b) = raw.strip_prefix("0b").or_else(|| raw.strip_prefix("0B")) {
        (2u32, b)
    } else if let Some(o) = raw.strip_prefix("0o").or_else(|| raw.strip_prefix("0O")) {
        (8u32, o)
    } else {
        (10u32, raw)
    };
    if digits.is_empty() {
        return Err(());
    }
    if radix == 10 {
        if !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err(());
        }
        let trimmed = digits.trim_start_matches('0');
        if trimmed.is_empty() {
            return Ok("0".to_owned());
        }
        return Ok(if negated {
            format!("-{trimmed}")
        } else {
            trimmed.to_owned()
        });
    }

    const BASE: u64 = 1_000_000_000;
    let mut limbs: Vec<u32> = Vec::new();
    for ch in digits.chars() {
        let d = ch.to_digit(radix).ok_or(())?;
        let mut carry = u64::from(d);
        for limb in &mut limbs {
            let cur = u64::from(*limb) * u64::from(radix) + carry;
            *limb = (cur % BASE) as u32;
            carry = cur / BASE;
        }
        while carry > 0 {
            limbs.push((carry % BASE) as u32);
            carry /= BASE;
        }
    }
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    let Some(&top) = limbs.last() else {
        return Ok("0".to_owned());
    };
    let mut out = String::new();
    if negated {
        out.push('-');
    }
    out.push_str(&top.to_string());
    for &limb in limbs[..limbs.len() - 1].iter().rev() {
        use std::fmt::Write;
        let _ = write!(&mut out, "{limb:09}");
    }
    Ok(out)
}
