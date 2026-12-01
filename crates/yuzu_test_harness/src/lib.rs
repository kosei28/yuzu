//! Shared UI and compile-fail test harness for `tests/ui/**/*.yuzu`.
//!
//! # Preconditions
//! - Depends only on `yuzu_base` and `yuzu_diagnostics`.
//!
//! # Postconditions
//! - Parses structured file directives (`// mode: ...`, `// expect-error: ...`) and inline
//!   line annotations (`//~ ERROR E0xxx: ...`) and validates emitted diagnostics against them.

#![forbid(unsafe_code)]

use yuzu_base::{FileId, SourceFile};
use yuzu_diagnostics::{Diagnostic, ErrorCode, Severity};

/// Execution mode declared at the top of a UI test fixture.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum UiTestMode {
    CheckPass,
    CheckFail,
    BuildPass,
}

/// Inline expectation attached to a specific 1-based line via `//~ ERROR E0xxx: ...`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExpectedLineDiag {
    pub line: u32,
    pub severity: Severity,
    pub code: Option<ErrorCode>,
    pub substring: String,
}

/// Parsed UI test specification extracted from a `.yuzu` fixture file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UiTestSpec {
    pub mode: UiTestMode,
    pub expected_codes: Vec<ErrorCode>,
    pub line_expectations: Vec<ExpectedLineDiag>,
}

/// Parse directives and inline `//~` annotations from a `.yuzu` UI test source.
pub fn parse_ui_spec(source: &str) -> Result<UiTestSpec, String> {
    let mut mode = UiTestMode::CheckPass;
    let mut expected_codes = Vec::new();
    let mut line_expectations = Vec::new();

    for (idx, line) in source.lines().enumerate() {
        let line_no = u32::try_from(idx + 1).unwrap_or(u32::MAX);
        let trimmed = line.trim();

        if let Some(rest) = trimmed.strip_prefix("// mode:") {
            mode = match rest.trim() {
                "check-pass" => UiTestMode::CheckPass,
                "check-fail" => UiTestMode::CheckFail,
                "build-pass" => UiTestMode::BuildPass,
                other => return Err(format!("line {line_no}: unknown UI mode `{other}`")),
            };
        } else if let Some(rest) = trimmed.strip_prefix("// expect-error:") {
            for token in rest.split([',', ' ']).filter(|s| !s.is_empty()) {
                let code = ErrorCode::parse(token)
                    .ok_or_else(|| format!("line {line_no}: unknown error code `{token}`"))?;
                expected_codes.push(code);
            }
        }

        if let Some(pos) = line.find("//~") {
            let annotation = line[pos + 3..].trim();
            let (severity, rest) = if let Some(r) = annotation.strip_prefix("ERROR") {
                (Severity::Error, r.trim())
            } else if let Some(r) = annotation.strip_prefix("WARNING") {
                (Severity::Warning, r.trim())
            } else {
                return Err(format!(
                    "line {line_no}: expected `ERROR` or `WARNING` after `//~`"
                ));
            };

            let (code, substring) = parse_optional_code_and_message(rest);
            line_expectations.push(ExpectedLineDiag {
                line: line_no,
                severity,
                code,
                substring: substring.to_owned(),
            });
        }
    }

    Ok(UiTestSpec {
        mode,
        expected_codes,
        line_expectations,
    })
}

fn parse_optional_code_and_message(rest: &str) -> (Option<ErrorCode>, &str) {
    let mut parts = rest.splitn(2, |c: char| c.is_whitespace() || c == ':');
    let first = parts.next().unwrap_or("");
    if let Some(code) = ErrorCode::parse(first) {
        let rem = rest[first.len()..].trim_start_matches([':', ' ', '\t']);
        (Some(code), rem)
    } else {
        (None, rest.trim_start_matches([':', ' ', '\t']))
    }
}

/// Validate compiler diagnostics against a parsed [`UiTestSpec`].
pub fn verify_ui_diagnostics(
    spec: &UiTestSpec,
    file: &SourceFile,
    diagnostics: &[Diagnostic],
) -> Result<(), String> {
    let has_errors = diagnostics.iter().any(|d| d.severity == Severity::Error);
    match spec.mode {
        UiTestMode::CheckPass | UiTestMode::BuildPass => {
            if has_errors {
                return Err(format!(
                    "expected pass in {:?} mode, but got {} error(s): {:?}",
                    spec.mode,
                    diagnostics
                        .iter()
                        .filter(|d| d.severity == Severity::Error)
                        .count(),
                    diagnostics
                ));
            }
        }
        UiTestMode::CheckFail => {
            if !has_errors {
                return Err("expected check-fail, but compiler produced no errors".to_owned());
            }
        }
    }

    for &expected_code in &spec.expected_codes {
        if !diagnostics.iter().any(|d| d.code == expected_code) {
            return Err(format!(
                "expected diagnostic code {expected_code}, but emitted codes were: {:?}",
                diagnostics.iter().map(|d| d.code).collect::<Vec<_>>()
            ));
        }
    }

    for exp in &spec.line_expectations {
        let matched = diagnostics.iter().any(|d| {
            if d.severity != exp.severity {
                return false;
            }
            if let Some(code) = exp.code
                && d.code != code
            {
                return false;
            }
            if !exp.substring.is_empty() && !d.message.contains(&exp.substring) {
                return false;
            }
            d.primary_span().is_some_and(|s| {
                s.file == FileId::new(file.id().raw())
                    && file.line_index().line_col(s.range.start()).line + 1 == exp.line
            })
        });
        if !matched {
            return Err(format!(
                "unmatched inline expectation at line {}: {:?}",
                exp.line, exp
            ));
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use yuzu_base::{Span, TextRange, TextSize};

    use super::*;

    #[test]
    fn parses_and_verifies_check_fail_fixture() {
        let src = "// mode: check-fail\n// expect-error: E0410\nmatch x { #A => 1 } //~ ERROR E0410: non-exhaustive\n";
        let spec = parse_ui_spec(src).unwrap();
        assert_eq!(spec.mode, UiTestMode::CheckFail);
        assert_eq!(spec.expected_codes, vec![ErrorCode::E0410]);
        assert_eq!(spec.line_expectations.len(), 1);
        assert_eq!(spec.line_expectations[0].line, 3);

        let file = SourceFile::new(FileId::new(0), "test.yuzu", src);
        let line3_offset = file.line_index().line_start(2).unwrap();
        let diag = Diagnostic::error(ErrorCode::E0410, "non-exhaustive match expression")
            .with_primary_label(
                Span::new(
                    file.id(),
                    TextRange::new(line3_offset, line3_offset + TextSize::from(5)),
                ),
                "missing arm",
            );

        verify_ui_diagnostics(&spec, &file, &[diag]).unwrap();
    }
}
