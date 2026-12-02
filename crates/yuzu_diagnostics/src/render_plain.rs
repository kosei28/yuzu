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
                let char_col = file.utf8_char_col(lc.line, lc.col);
                let _ = writeln!(
                    out,
                    "  --> {}:{}:{}",
                    file.name(),
                    lc.line + 1,
                    char_col + 1
                );
                if let Some(src_line) = file.line_text(lc.line) {
                    let _ = writeln!(out, "   | {src_line}");
                    let line_start = file
                        .line_index()
                        .line_start(lc.line)
                        .map(usize::from)
                        .unwrap_or(0);
                    let start_rel = clamp_char_boundary(src_line, lc.col as usize);
                    let end_abs = usize::from(label.span.range.end());
                    // Clamp multi-line spans to the end of the starting line.
                    let end_rel = clamp_char_boundary(
                        src_line,
                        end_abs.saturating_sub(line_start).max(start_rel),
                    );
                    let caret_count = src_line[start_rel..end_rel].chars().count().max(1);
                    let pad = " ".repeat(char_col);
                    let carets = marker.repeat(caret_count);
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

fn clamp_char_boundary(s: &str, byte_offset: usize) -> usize {
    let mut idx = byte_offset.min(s.len());
    while idx > 0 && !s.is_char_boundary(idx) {
        idx -= 1;
    }
    idx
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

    #[test]
    fn renders_multibyte_utf8_and_multiline_spans_accurately() {
        let text = "let a = \"日本語\"; let x: Int = \"ok\";\nlet y = 1;\n";
        let file = SourceFile::new(FileId::new(0), "utf8.yuzu", text);
        let ok_start = text.find("\"ok\"").unwrap();
        let ok_end = ok_start + "\"ok\"".len();
        let diag_utf8 = Diagnostic::error(ErrorCode::E0300, "mismatch").with_primary_label(
            Span::new(
                FileId::new(0),
                TextRange::new((ok_start as u32).into(), (ok_end as u32).into()),
            ),
            "here",
        );
        let rendered_utf8 = render_plain(&[diag_utf8], |id| (id == file.id()).then_some(&file));
        let expected_char_col = text[..ok_start].chars().count();
        assert!(rendered_utf8.contains(&format!("--> utf8.yuzu:1:{}", expected_char_col + 1)));
        assert!(
            rendered_utf8.contains(&format!("   | {}^^^^ here", " ".repeat(expected_char_col)))
        );

        // Multi-line span must clamp carets to the end of line 1 instead of overflowing.
        let multi = Diagnostic::error(ErrorCode::E0104, "multiline").with_primary_label(
            Span::new(
                FileId::new(0),
                TextRange::new((ok_start as u32).into(), (text.len() as u32).into()),
            ),
            "spans lines",
        );
        let rendered_multi = render_plain(&[multi], |id| (id == file.id()).then_some(&file));
        // On line 1, `"ok";` is 5 chars from ok_start to end of line 1.
        assert!(
            rendered_multi.contains(&format!(
                "   | {}^^^^^ spans lines",
                " ".repeat(expected_char_col)
            )),
            "unexpected multi-line render:\n{rendered_multi}"
        );
    }
}
