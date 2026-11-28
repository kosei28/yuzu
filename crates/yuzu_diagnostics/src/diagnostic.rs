//! Core diagnostic structs and deterministic collector sink.

use serde::{Deserialize, Serialize};
use yuzu_base::Span;

use crate::ErrorCode;

/// Severity level of a [`Diagnostic`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Severity {
    Error,
    Warning,
    Note,
}

/// Visual emphasis of a [`Label`] attached to a source [`Span`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum LabelStyle {
    Primary,
    Secondary,
}

/// Annotated span attached to a [`Diagnostic`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Label {
    pub span: Span,
    pub style: LabelStyle,
    pub message: String,
}

/// Machine-applicable text replacement suggestion (for CLI hints and future LSP Quick Fix).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Suggestion {
    pub span: Span,
    pub replacement: String,
    pub message: String,
}

/// Presentation-independent compiler diagnostic.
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
    /// Construct a new error-severity [`Diagnostic`].
    #[must_use]
    pub fn error(code: ErrorCode, message: impl Into<String>) -> Self {
        Self {
            code,
            severity: Severity::Error,
            message: message.into(),
            labels: Vec::new(),
            notes: Vec::new(),
            suggestions: Vec::new(),
        }
    }

    /// Construct a new warning-severity [`Diagnostic`].
    #[must_use]
    pub fn warning(code: ErrorCode, message: impl Into<String>) -> Self {
        Self {
            code,
            severity: Severity::Warning,
            message: message.into(),
            labels: Vec::new(),
            notes: Vec::new(),
            suggestions: Vec::new(),
        }
    }

    /// Attach a primary span label.
    #[must_use]
    pub fn with_primary_label(mut self, span: Span, message: impl Into<String>) -> Self {
        self.labels.push(Label {
            span,
            style: LabelStyle::Primary,
            message: message.into(),
        });
        self
    }

    /// Attach a secondary span label (e.g. defining module of an opaque type).
    #[must_use]
    pub fn with_secondary_label(mut self, span: Span, message: impl Into<String>) -> Self {
        self.labels.push(Label {
            span,
            style: LabelStyle::Secondary,
            message: message.into(),
        });
        self
    }

    /// Attach an explanatory note.
    #[must_use]
    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    /// Attach a machine-applicable fix suggestion.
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

    /// Return the primary span if present, else the first label span if any.
    #[must_use]
    pub fn primary_span(&self) -> Option<Span> {
        self.labels
            .iter()
            .find(|l| l.style == LabelStyle::Primary)
            .or_else(|| self.labels.first())
            .map(|l| l.span)
    }
}

/// Deterministic collector for diagnostics emitted across compiler phases.
#[derive(Clone, Debug, Default)]
pub struct DiagnosticSink {
    diagnostics: Vec<Diagnostic>,
}

impl DiagnosticSink {
    /// Create a new empty [`DiagnosticSink`].
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Record a diagnostic.
    pub fn push(&mut self, diagnostic: Diagnostic) {
        self.diagnostics.push(diagnostic);
    }

    /// Append all diagnostics from another sink or iterator.
    pub fn extend<I: IntoIterator<Item = Diagnostic>>(&mut self, iter: I) {
        self.diagnostics.extend(iter);
    }

    /// Return `true` if at least one error-severity diagnostic was emitted.
    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
    }

    /// Count error-severity diagnostics.
    #[must_use]
    pub fn error_count(&self) -> usize {
        self.diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .count()
    }

    /// Count warning-severity diagnostics.
    #[must_use]
    pub fn warning_count(&self) -> usize {
        self.diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Warning)
            .count()
    }

    /// Borrow all collected diagnostics.
    #[must_use]
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    /// Consume the sink and return all diagnostics.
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
            Diagnostic::warning(ErrorCode::W0420, "unused variable `x`")
                .with_primary_label(Span::new(f0, TextRange::new(4.into(), 5.into())), "unused"),
        );

        sink.sort_deterministic();
        assert_eq!(sink.error_count(), 1);
        assert_eq!(sink.warning_count(), 1);
        assert!(sink.has_errors());
        assert_eq!(sink.diagnostics()[0].code, ErrorCode::W0420);
        assert_eq!(sink.diagnostics()[1].code, ErrorCode::E0310);

        let json = serde_json::to_string(sink.diagnostics()).unwrap();
        let round_trip: Vec<Diagnostic> = serde_json::from_str(&json).unwrap();
        assert_eq!(round_trip, sink.diagnostics());
    }
}
