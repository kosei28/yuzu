//! Embedded Yuzu standard library metadata and minimal JS runtime modules (`_std/*.mjs`).
//!
//! # Preconditions
//! - Depends only on `yuzu_base`.
//!
//! # Postconditions
//! - Provides zero-dependency ESM runtime helpers (`runtime.mjs`, `core.mjs`) embedded directly
//!   into the compiler binary via `include_str!`.

#![forbid(unsafe_code)]

/// Minimal runtime helper module (`$yuzuEq`, `$yuzuSpawn`).
pub const RUNTIME_MJS: &str = include_str!("../../../std/runtime/runtime.mjs");

/// Core prelude runtime functions (`Int::div`, `Int::rem`, `String::len`, `String::contains`,
/// `Array::get`, `Array::len`, `Dict::*`).
pub const CORE_MJS: &str = include_str!("../../../std/runtime/core.mjs");

/// Built-in prelude function identifiers directly backed by `_std/core.mjs`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum StdBuiltinFn {
    IntDiv,
    IntRem,
    StringLen,
    StringContains,
    ArrayGet,
    ArrayLen,
    DictEmpty,
    DictGet,
    DictSet,
}

impl StdBuiltinFn {
    /// Look up a `Module::member` prelude function.
    #[must_use]
    pub fn lookup(module: &str, member: &str) -> Option<Self> {
        Some(match (module, member) {
            ("Int", "div") => Self::IntDiv,
            ("Int", "rem") => Self::IntRem,
            ("String", "len") => Self::StringLen,
            ("String", "contains") => Self::StringContains,
            ("Array", "get") => Self::ArrayGet,
            ("Array", "len") => Self::ArrayLen,
            ("Dict", "empty") => Self::DictEmpty,
            ("Dict", "get") => Self::DictGet,
            ("Dict", "set") => Self::DictSet,
            _ => return None,
        })
    }

    /// Exported symbol name inside `_std/core.mjs`.
    #[must_use]
    pub const fn js_export_name(self) -> &'static str {
        match self {
            Self::IntDiv => "$yuzu_Int_div",
            Self::IntRem => "$yuzu_Int_rem",
            Self::StringLen => "$yuzu_String_len",
            Self::StringContains => "$yuzu_String_contains",
            Self::ArrayGet => "$yuzu_Array_get",
            Self::ArrayLen => "$yuzu_Array_len",
            Self::DictEmpty => "$yuzu_Dict_empty",
            Self::DictGet => "$yuzu_Dict_get",
            Self::DictSet => "$yuzu_Dict_set",
        }
    }
}
