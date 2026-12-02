//! Structured diagnostic error and warning codes mapped 1-to-1 to compiler phases.

use std::fmt;

use serde::{Deserialize, Serialize};

use crate::Severity;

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
        $variant:ident => ($code:literal, $severity:ident, $phase:ident, $title:literal)
    ),* $(,)?) => {
        /// Stable diagnostic identifier used in CLI output, JSON output, UI tests, and `yuzu explain`.
        #[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
        pub enum ErrorCode {
            $($variant),*
        }

        impl ErrorCode {
            #[must_use]
            pub const fn all() -> &'static [Self] {
                &[$(Self::$variant),*]
            }

            #[must_use]
            pub const fn as_str(self) -> &'static str {
                match self {
                    $(Self::$variant => $code),*
                }
            }

            #[must_use]
            pub const fn severity(self) -> Severity {
                match self {
                    $(Self::$variant => Severity::$severity),*
                }
            }

            #[must_use]
            pub const fn phase(self) -> DiagnosticPhase {
                match self {
                    $(Self::$variant => DiagnosticPhase::$phase),*
                }
            }

            #[must_use]
            pub const fn title(self) -> &'static str {
                match self {
                    $(Self::$variant => $title),*
                }
            }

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
    E0001 => ("E0001", Error, Driver, "I/O or source file load failure"),
    E0002 => ("E0002", Error, Driver, "Invalid yuzu.json manifest"),
    E0003 => ("E0003", Error, Driver, "Invalid module specifier or output path collision"),

    // E0100-E0199: Syntax / Lexer / HIR
    E0100 => ("E0100", Error, Syntax, "Invalid lexical token"),
    E0101 => ("E0101", Error, Syntax, "Unterminated block comment"),
    E0102 => ("E0102", Error, Syntax, "Unterminated string literal"),
    E0103 => ("E0103", Error, Syntax, "Invalid escape sequence"),
    E0104 => ("E0104", Error, Syntax, "Syntax error"),
    E0105 => ("E0105", Error, Syntax, "Non-associative comparison operator chaining"),
    E0106 => ("E0106", Error, Syntax, "Integer literal outside IEEE 754 safe integer range"),
    E0107 => ("E0107", Error, Syntax, "Invalid pipe target (call form required)"),

    // E0200-E0299: Module Graph / Name Resolution / Visibility
    E0200 => ("E0200", Error, Resolve, "Unresolved identifier or path"),
    E0201 => ("E0201", Error, Resolve, "Circular file import detected"),
    E0202 => ("E0202", Error, Resolve, "Duplicate definition or binding"),
    E0203 => ("E0203", Error, Resolve, "Private item accessed outside defining module"),
    E0204 => ("E0204", Error, Resolve, "Unknown standard library module"),
    E0205 => ("E0205", Error, Resolve, "npm specifier is only allowed in extern blocks"),
    E0206 => ("E0206", Error, Resolve, "Assignment target must be a mutable local variable"),
    E0208 => ("E0208", Error, Resolve, "Private type exposed in public API"),

    // E0300-E0399: Type System / Row Unification / Opaque / Recursive Types
    E0300 => ("E0300", Error, Type, "Type mismatch"),
    E0301 => ("E0301", Error, Type, "Arity mismatch"),
    E0302 => ("E0302", Error, Type, "Infinite type (occurs check failed)"),
    E0310 => ("E0310", Error, Type, "Record row mismatch (missing or extra fields)"),
    E0311 => ("E0311", Error, Type, "Row lacks constraint violation (duplicate field or variant tag)"),
    E0312 => ("E0312", Error, Type, "Variant payload mismatch"),
    E0320 => ("E0320", Error, Type, "Opaque type boundary violation"),
    E0330 => ("E0330", Error, Type, "Unguarded cyclic type or recursive type depth limit exceeded"),
    E0340 => ("E0340", Error, Type, "Ambiguous operator operand type"),
    E0341 => ("E0341", Error, Type, "Type does not support operator"),

    // E0400-E0499: Effects / Async / Exhaustiveness
    E0401 => ("E0401", Error, Type, "Undeclared Ask context requirement"),
    E0402 => ("E0402", Error, Type, "Undeclared Throw error variant"),
    E0410 => ("E0410", Error, Analysis, "Non-exhaustive match expression"),
    E0411 => ("E0411", Error, Type, "Catch arm handles variant tag never thrown by try body"),
    E0420 => ("E0420", Error, Type, "await used outside async context"),

    // E0500-E0599: Comptime / Reflection
    E0501 => ("E0501", Error, Comptime, "Comptime evaluation limit exceeded or cyclic const initialization"),
    E0502 => ("E0502", Error, Comptime, "Compile::error triggered"),
    E0503 => ("E0503", Error, Comptime, "Expression is not a compile-time constant"),
    E0504 => ("E0504", Error, Comptime, "Comptime specialization limit exceeded"),
    E0510 => ("E0510", Error, Comptime, "Invalid type reflection target"),
    E0511 => ("E0511", Error, Comptime, "Type::callDecl target declaration not found or private"),

    // W0xxx: Warnings
    W0401 => ("W0401", Warning, Type, "Unused Ask context declaration"),
    W0402 => ("W0402", Warning, Type, "Unused Throw variant declaration"),
    W0410 => ("W0410", Warning, Analysis, "Unreachable match or catch arm"),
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
            let expected_sev = if code.as_str().starts_with('W') {
                Severity::Warning
            } else {
                Severity::Error
            };
            assert_eq!(code.severity(), expected_sev);
        }
        assert_eq!(ErrorCode::parse("E9999"), None);
    }
}
