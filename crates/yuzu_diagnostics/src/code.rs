//! Structured diagnostic error and warning codes mapped 1-to-1 to compiler phases.

use std::fmt;

use serde::{Deserialize, Serialize};

/// Compiler phase owning a diagnostic code band.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum DiagnosticPhase {
    Driver,
    Syntax,
    Resolve,
    Type,
    Analysis,
    Comptime,
}

macro_rules! define_error_codes {
    ($(
        $variant:ident => ($code:literal, $phase:ident, $title:literal)
    ),* $(,)?) => {
        /// Stable diagnostic identifier used in CLI output, JSON output, UI tests, and `yuzu explain`.
        #[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
        pub enum ErrorCode {
            $($variant),*
        }

        impl ErrorCode {
            /// All defined diagnostic codes in canonical order.
            #[must_use]
            pub const fn all() -> &'static [Self] {
                &[$(Self::$variant),*]
            }

            /// Canonical code string (e.g. `"E0310"`).
            #[must_use]
            pub const fn as_str(self) -> &'static str {
                match self {
                    $(Self::$variant => $code),*
                }
            }

            /// Compiler phase responsible for this code.
            #[must_use]
            pub const fn phase(self) -> DiagnosticPhase {
                match self {
                    $(Self::$variant => DiagnosticPhase::$phase),*
                }
            }

            /// Concise human-readable title for `yuzu explain`.
            #[must_use]
            pub const fn title(self) -> &'static str {
                match self {
                    $(Self::$variant => $title),*
                }
            }

            /// Look up an [`ErrorCode`] by its canonical code string.
            #[must_use]
            pub fn parse(code: &str) -> Option<Self> {
                match code {
                    $($code => Some(Self::$variant)),*,
                    _ => None,
                }
            }
        }
    };
}

define_error_codes! {
    // E0001-E0099: Driver / Config / Module Specifier
    E0001 => ("E0001", Driver, "I/O or source file load failure"),
    E0002 => ("E0002", Driver, "Invalid yuzu.json manifest"),
    E0003 => ("E0003", Driver, "Invalid module specifier"),

    // E0100-E0199: Syntax / Lexer / HIR
    E0100 => ("E0100", Syntax, "Invalid lexical token"),
    E0101 => ("E0101", Syntax, "Unterminated block comment"),
    E0102 => ("E0102", Syntax, "Unterminated string literal"),
    E0103 => ("E0103", Syntax, "Invalid escape sequence"),
    E0104 => ("E0104", Syntax, "Syntax error"),
    E0105 => ("E0105", Syntax, "Non-associative comparison operator chaining"),
    E0106 => ("E0106", Syntax, "Integer literal outside IEEE 754 safe integer range"),
    E0107 => ("E0107", Syntax, "Invalid pipe target (call form required)"),

    // E0200-E0299: Module Graph / Name Resolution / Visibility
    E0200 => ("E0200", Resolve, "Unresolved identifier or path"),
    E0201 => ("E0201", Resolve, "Circular file import detected"),
    E0202 => ("E0202", Resolve, "Duplicate definition in module scope"),
    E0203 => ("E0203", Resolve, "Private item accessed outside defining module"),
    E0204 => ("E0204", Resolve, "Unknown standard library module"),
    E0205 => ("E0205", Resolve, "npm specifier is only allowed in extern blocks"),
    E0206 => ("E0206", Resolve, "Assignment target must be a mutable local variable"),
    E0208 => ("E0208", Resolve, "Private type exposed in public API"),

    // E0300-E0399: Type System / Row Unification / Opaque / Recursive Types
    E0300 => ("E0300", Type, "Type mismatch"),
    E0301 => ("E0301", Type, "Arity mismatch"),
    E0302 => ("E0302", Type, "Infinite type (occurs check failed)"),
    E0310 => ("E0310", Type, "Record row mismatch (missing or extra fields)"),
    E0311 => ("E0311", Type, "Record row lacks constraint violation (duplicate label)"),
    E0312 => ("E0312", Type, "Variant payload mismatch"),
    E0320 => ("E0320", Type, "Opaque type boundary violation"),
    E0330 => ("E0330", Type, "Unguarded cyclic type alias"),
    E0340 => ("E0340", Type, "Ambiguous operator operand type"),
    E0341 => ("E0341", Type, "Type does not support operator"),

    // E0400-E0499: Effects / Async / Exhaustiveness / Must-Use
    E0401 => ("E0401", Analysis, "Undeclared Ask context requirement"),
    E0402 => ("E0402", Analysis, "Undeclared Throw error variant"),
    E0410 => ("E0410", Analysis, "Non-exhaustive match expression"),
    E0411 => ("E0411", Analysis, "Catch arm handles variant tag never thrown by try body"),
    E0420 => ("E0420", Analysis, "await used outside async or detach context"),
    E0421 => ("E0421", Analysis, "Unhandled Throw effect inside detach block"),
    E0430 => ("E0430", Analysis, "Must-use Task value discarded without consumption"),

    // E0500-E0599: Comptime / Reflection
    E0501 => ("E0501", Comptime, "Comptime evaluation step limit exceeded"),
    E0502 => ("E0502", Comptime, "Compile::error triggered"),
    E0503 => ("E0503", Comptime, "Expression is not a compile-time constant"),
    E0504 => ("E0504", Comptime, "Comptime specialization limit exceeded"),
    E0510 => ("E0510", Comptime, "Invalid type reflection target"),
    E0511 => ("E0511", Comptime, "Type::callDecl target declaration not found or private"),

    // W0xxx: Warnings
    W0401 => ("W0401", Analysis, "Unused Ask context declaration"),
    W0402 => ("W0402", Analysis, "Unused Throw variant declaration"),
    W0410 => ("W0410", Analysis, "Unreachable match or catch arm"),
    W0420 => ("W0420", Analysis, "Unused local binding"),
}

impl fmt::Display for ErrorCode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

#[cfg(test)]
mod tests {
    use yuzu_base::fx_index_set;

    use super::*;

    #[test]
    fn all_error_codes_are_unique_and_round_trip() {
        let mut seen = fx_index_set();
        for &code in ErrorCode::all() {
            assert!(
                seen.insert(code.as_str()),
                "duplicate code string {}",
                code.as_str()
            );
            assert_eq!(ErrorCode::parse(code.as_str()), Some(code));
            assert!(!code.title().is_empty());
        }
        assert_eq!(ErrorCode::parse("E9999"), None);
    }
}
