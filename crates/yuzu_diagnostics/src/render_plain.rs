//! Deterministic plain-text diagnostic renderer for snapshot and UI tests.

use std::fmt::Write as _;

use yuzu_base::{FileId, SourceFile};

use crate::{Diagnostic, LabelStyle, Severity};

/// Render a list of diagnostics to stable, ANSI-free plain text.
#[must_use]
pub fn render_plain<'a, F>(diagnostics: &[Diagnostic], mut get_file: F) -> String
where
    F: FnMut(FileId) -> Option<&'a SourceFile>,
{
    let mut out = String::new();
    for (idx, diag) in diagnostics.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        let sev = match diag.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Note => "note",
        };
        let _ = writeln!(out, "{sev}[{}]: {}", diag.code, diag.message);

        for label in &diag.labels {
            let marker = match label.style {
                LabelStyle::Primary => "^",
                LabelStyle::Secondary => "-",
            };
            if let Some(file) = get_file(label.span.file) {
                let lc = file.line_index().line_col(label.span.range.start());
                let (line, col) = lc.to_one_based();
                let _ = writeln!(out, "  --> {}:{line}:{col}", file.name());
                if let Some(src_line) = file.line_text(lc.line) {
                    let _ = writeln!(out, "   | {src_line}");
                    let len = usize::from(label.span.range.len()).max(1);
                    let pad = " ".repeat(lc.col as usize);
                    let carets = marker.repeat(len);
                    if label.message.is_empty() {
                        let _ = writeln!(out, "   | {pad}{carets}");
                    } else {
                        let _ = writeln!(out, "   | {pad}{carets} {}", label.message);
                    }
                }
            } else {
                let _ = writeln!(
                    out,
                    "  --> file#{}:{}..{} {}",
                    label.span.file.raw(),
                    u32::from(label.span.range.start()),
                    u32::from(label.span.range.end()),
                    label.message
                );
            }
        }

        for note in &diag.notes {
            let _ = writeln!(out, "   = note: {note}");
        }
        for suggestion in &diag.suggestions {
            let _ = writeln!(
                out,
                "   = help: {} (`{}`)",
                suggestion.message, suggestion.replacement
            );
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use yuzu_base::{Span, TextRange};

    use super::*;
    use crate::ErrorCode;

    #[test]
    fn renders_clean_plain_diagnostic() {
        let file = SourceFile::new(FileId::new(0), "src/main.yuzu", "let x: Int = \"bad\";");
        let diag = Diagnostic::error(
            ErrorCode::E0300,
            "type mismatch: expected `Int`, found `String`",
        )
        .with_primary_label(
            Span::new(FileId::new(0), TextRange::new(13.into(), 18.into())),
            "expected `Int`",
        )
        .with_note("implicit conversions between types are not allowed");

        let rendered = render_plain(&[diag], |id| (id == file.id()).then_some(&file));
        assert!(rendered.contains("error[E0300]: type mismatch"));
        assert!(rendered.contains("--> src/main.yuzu:1:14"));
        assert!(rendered.contains("^^^^^ expected `Int`"));
        assert!(rendered.contains("= note: implicit conversions"));
    }
}
