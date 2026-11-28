//! Presentation-independent diagnostic data model, error code registry, and plain renderer.
//!
//! # Preconditions
//! - Depends only on `yuzu_base` and `serde`. Never depends on terminal renderers (`ariadne`) or I/O.
//!
//! # Postconditions
//! - All diagnostics carry structured error codes (`E0xxx` / `W0xxx`), spans, labels, notes,
//!   and optional machine-applicable suggestions.
//! - Diagnostic ordering is deterministic via [`DiagnosticSink::sort_deterministic`].

#![forbid(unsafe_code)]

pub mod code;
pub mod diagnostic;
pub mod render_plain;

pub use code::{DiagnosticPhase, ErrorCode};
pub use diagnostic::{Diagnostic, DiagnosticSink, Label, LabelStyle, Severity, Suggestion};
pub use render_plain::render_plain;
