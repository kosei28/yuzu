//! Embedded Yuzu standard library metadata and minimal JS runtime modules (`_std/*.mjs`).
//!
//! # Preconditions
//! - Depends only on `yuzu_base`.
//!
//! # Postconditions
//! - Provides zero-dependency ESM runtime helpers (`runtime.mjs`, `core.mjs`, `async.mjs`)
//!   embedded directly into the compiler binary via `include_str!`.

#![forbid(unsafe_code)]

/// Minimal runtime helper module (`$yuzuEq`, `$yuzuSpawn`).
pub const RUNTIME_MJS: &str = include_str!("../../../std/runtime/runtime.mjs");

/// Core prelude runtime functions (`Int::div`, `Int::rem`, `String::len`, `String::contains`,
/// `Array::get`, `Array::len`, `Dict::*`).
pub const CORE_MJS: &str = include_str!("../../../std/runtime/core.mjs");

/// Async runtime helpers (`Async::all`).
pub const ASYNC_MJS: &str = include_str!("../../../std/runtime/async.mjs");

/// Standard library module identifiers importable via `from "std:<name>" use ...`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum StdModule {
    Prelude,
    Async,
    Ffi,
    Json,
    Type,
}

impl StdModule {
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "prelude" => Self::Prelude,
            "async" => Self::Async,
            "ffi" => Self::Ffi,
            "json" => Self::Json,
            "type" => Self::Type,
            _ => return None,
        })
    }
}

/// Built-in standard library nominal types (beyond `std:prelude` primitives).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum StdBuiltinType {
    /// `std:ffi::Unknown` — opaque external JS value.
    Unknown,
}

impl StdBuiltinType {
    #[must_use]
    pub fn lookup(module: StdModule, name: &str) -> Option<Self> {
        match (module, name) {
            (StdModule::Ffi, "Unknown") => Some(Self::Unknown),
            _ => None,
        }
    }

    #[must_use]
    pub const fn display_name(self) -> &'static str {
        match self {
            Self::Unknown => "Unknown",
        }
    }
}

/// Which `_std/*.mjs` runtime file exports a [`StdBuiltinFn`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum StdRuntimeFile {
    Core,
    Async,
}

/// Built-in standard library functions backed by `_std/*.mjs`.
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
    AsyncAll,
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

    /// Look up a member function inside an explicitly imported `std:*` module.
    #[must_use]
    pub fn lookup_in_std(module: StdModule, member: &str) -> Option<Self> {
        match (module, member) {
            (StdModule::Async, "all") => Some(Self::AsyncAll),
            _ => None,
        }
    }

    /// Which `_std/*.mjs` module file backs this function.
    #[must_use]
    pub const fn runtime_file(self) -> StdRuntimeFile {
        match self {
            Self::AsyncAll => StdRuntimeFile::Async,
            _ => StdRuntimeFile::Core,
        }
    }

    /// Exported symbol name inside `_std/core.mjs` or `_std/async.mjs`.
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
            Self::AsyncAll => "$yuzu_Async_all",
        }
    }
}
