//! Core diagnostic structs and deterministic collector sink.

use serde::{Deserialize, Serialize};
use yuzu_base::{Span, ice};

use crate::ErrorCode;

#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Severity {
    Error,
    Warning,
    Note,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum LabelStyle {
    Primary,
    Secondary,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Label {
    pub span: Span,
    pub style: LabelStyle,
    pub message: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Suggestion {
    pub span: Span,
    pub replacement: String,
    pub message: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Diagnostic {
    pub code: ErrorCode,
    pub severity: Severity,
    pub message: String,
    pub labels: Vec<Label>,
    pub notes: Vec<String>,
    pub suggestions: Vec<Suggestion>,
}

impl Diagnostic {
    #[must_use]
    pub fn new(code: ErrorCode, message: impl Into<String>) -> Self {
        Self {
            code,
            severity: code.severity(),
            message: message.into(),
            labels: Vec::new(),
            notes: Vec::new(),
            suggestions: Vec::new(),
        }
    }

    #[must_use]
    pub fn error(code: ErrorCode, message: impl Into<String>) -> Self {
        if code.severity() != Severity::Error {
            ice!(
                "Diagnostic::error called with non-error code `{}`",
                code.as_str()
            );
        }
        Self::new(code, message)
    }

    #[must_use]
    pub fn warning(code: ErrorCode, message: impl Into<String>) -> Self {
        if code.severity() != Severity::Warning {
            ice!(
                "Diagnostic::warning called with non-warning code `{}`",
                code.as_str()
            );
        }
        Self::new(code, message)
    }

    #[must_use]
    pub fn with_primary_label(mut self, span: Span, message: impl Into<String>) -> Self {
        self.labels.push(Label {
            span,
            style: LabelStyle::Primary,
            message: message.into(),
        });
        self
    }

    #[must_use]
    pub fn with_secondary_label(mut self, span: Span, message: impl Into<String>) -> Self {
        self.labels.push(Label {
            span,
            style: LabelStyle::Secondary,
            message: message.into(),
        });
        self
    }

    #[must_use]
    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    #[must_use]
    pub fn with_suggestion(
        mut self,
        span: Span,
        replacement: impl Into<String>,
        message: impl Into<String>,
    ) -> Self {
        self.suggestions.push(Suggestion {
            span,
            replacement: replacement.into(),
            message: message.into(),
        });
        self
    }

    /// Return the primary label span if present, else the first label span if any.
    #[must_use]
    pub fn primary_span(&self) -> Option<Span> {
        self.labels
            .iter()
            .find(|l| l.style == LabelStyle::Primary)
            .or_else(|| self.labels.first())
            .map(|l| l.span)
    }
}

#[derive(Clone, Debug, Default)]
pub struct DiagnosticSink {
    diagnostics: Vec<Diagnostic>,
}

impl DiagnosticSink {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push(&mut self, diagnostic: Diagnostic) {
        self.diagnostics.push(diagnostic);
    }

    pub fn extend<I: IntoIterator<Item = Diagnostic>>(&mut self, iter: I) {
        self.diagnostics.extend(iter);
    }

    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
    }

    #[must_use]
    pub fn error_count(&self) -> usize {
        self.diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .count()
    }

    #[must_use]
    pub fn warning_count(&self) -> usize {
        self.diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Warning)
            .count()
    }

    #[must_use]
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    #[must_use]
    pub fn into_vec(self) -> Vec<Diagnostic> {
        self.diagnostics
    }

    /// Sort diagnostics deterministically by `(file, start, end, severity, code, message)`.
    pub fn sort_deterministic(&mut self) {
        fn sort_key(d: &Diagnostic) -> (u32, u32, u32, Severity, ErrorCode, &str) {
            let (file, start, end) = d.primary_span().map_or((u32::MAX, 0, 0), |s| {
                (
                    s.file.raw(),
                    u32::from(s.range.start()),
                    u32::from(s.range.end()),
                )
            });
            (file, start, end, d.severity, d.code, d.message.as_str())
        }
        self.diagnostics
            .sort_by(|a, b| sort_key(a).cmp(&sort_key(b)));
    }
}

#[cfg(test)]
mod tests {
    use yuzu_base::{FileId, TextRange};

    use super::*;

    #[test]
    fn sink_sorts_deterministically_and_serializes() {
        let f0 = FileId::new(0);
        let mut sink = DiagnosticSink::new();
        sink.push(
            Diagnostic::error(ErrorCode::E0310, "missing field `email`")
                .with_primary_label(Span::new(f0, TextRange::new(20.into(), 25.into())), "here"),
        );
        sink.push(
            Diagnostic::warning(ErrorCode::W0410, "unreachable arm")
                .with_primary_label(Span::new(f0, TextRange::new(4.into(), 5.into())), "dead"),
        );

        sink.sort_deterministic();
        assert_eq!(sink.error_count(), 1);
        assert_eq!(sink.warning_count(), 1);
        assert!(sink.has_errors());
        assert_eq!(sink.diagnostics()[0].code, ErrorCode::W0410);
        assert_eq!(sink.diagnostics()[1].code, ErrorCode::E0310);

        let json = serde_json::to_string(sink.diagnostics()).unwrap();
        let round_trip: Vec<Diagnostic> = serde_json::from_str(&json).unwrap();
        assert_eq!(round_trip, sink.diagnostics());
    }

    #[test]
    #[should_panic(expected = "ICE")]
    fn error_constructor_rejects_warning_code() {
        let _ = Diagnostic::error(ErrorCode::W0410, "invalid");
    }

    #[test]
    #[should_panic(expected = "ICE")]
    fn warning_constructor_rejects_error_code() {
        let _ = Diagnostic::warning(ErrorCode::E0300, "invalid");
    }
}
