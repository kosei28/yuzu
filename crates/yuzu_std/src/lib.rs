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

/// JSON RFC 8259 bridge helpers (`Json::getStr`, `$yuzu_Json_parseRaw`, `$yuzu_Json_stringifyRaw`).
pub const JSON_BRIDGE_MJS: &str = include_str!("../../../std/runtime/json_bridge.mjs");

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

/// Built-in standard library nominal/recursive types (beyond `std:prelude` primitives).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum StdBuiltinType {
    /// `std:ffi::Unknown` — opaque external JS value.
    Unknown,
    /// `std:json::Value` — recursive JSON AST variant type.
    JsonValue,
}

impl StdBuiltinType {
    #[must_use]
    pub fn lookup(module: StdModule, name: &str) -> Option<Self> {
        match (module, name) {
            (StdModule::Ffi, "Unknown") => Some(Self::Unknown),
            (StdModule::Json, "Value") => Some(Self::JsonValue),
            _ => None,
        }
    }

    #[must_use]
    pub const fn display_name(self) -> &'static str {
        match self {
            Self::Unknown => "Unknown",
            Self::JsonValue => "Json::Value",
        }
    }
}

/// Which `_std/*.mjs` runtime file exports a [`StdBuiltinFn`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum StdRuntimeFile {
    Core,
    Async,
    Json,
}

/// Built-in standard library functions (runtime `_std/*.mjs` or compile-time `std:type`/`Compile`).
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
    // Compile-time error reporting (prelude)
    CompileError,
    // `std:type` compile-time reflection builtins
    TypeIsRecord,
    TypeFields,
    TypeIsVariant,
    TypeVariants,
    TypeIsOpaque,
    TypeIsOption,
    TypeInner,
    TypeIsArray,
    TypeIsTuple,
    TypeIsDict,
    TypeIsPrimitive,
    TypeHasDecl,
    TypeCallDecl,
    // `std:json` public & runtime bridge functions
    JsonDecode,
    JsonEncode,
    JsonGetStr,
    JsonParseRaw,
    JsonStringifyRaw,
    JsonIsSafeInt,
    JsonDictEntries,
    JsonDictFromEntries,
    JsonArrPush,
    JsonDictPut,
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
            ("Compile", "error") => Self::CompileError,
            _ => return None,
        })
    }

    /// Look up a member function inside an explicitly imported `std:*` module.
    #[must_use]
    pub fn lookup_in_std(module: StdModule, member: &str) -> Option<Self> {
        Some(match (module, member) {
            (StdModule::Async, "all") => Self::AsyncAll,
            (StdModule::Json, "decode") => Self::JsonDecode,
            (StdModule::Json, "encode") => Self::JsonEncode,
            (StdModule::Json, "getStr") => Self::JsonGetStr,
            (StdModule::Type, "isRecord") => Self::TypeIsRecord,
            (StdModule::Type, "fields") => Self::TypeFields,
            (StdModule::Type, "isVariant") => Self::TypeIsVariant,
            (StdModule::Type, "variants") => Self::TypeVariants,
            (StdModule::Type, "isOpaque") => Self::TypeIsOpaque,
            (StdModule::Type, "isOption") => Self::TypeIsOption,
            (StdModule::Type, "inner") => Self::TypeInner,
            (StdModule::Type, "isArray") => Self::TypeIsArray,
            (StdModule::Type, "isTuple") => Self::TypeIsTuple,
            (StdModule::Type, "isDict") => Self::TypeIsDict,
            (StdModule::Type, "isPrimitive") => Self::TypeIsPrimitive,
            (StdModule::Type, "hasDecl") => Self::TypeHasDecl,
            (StdModule::Type, "callDecl") => Self::TypeCallDecl,
            _ => return None,
        })
    }

    /// Returns `true` if this builtin is a compile-time-only intrinsic (never emitted to JS).
    #[must_use]
    pub const fn is_comptime_only(self) -> bool {
        matches!(
            self,
            Self::CompileError
                | Self::TypeIsRecord
                | Self::TypeFields
                | Self::TypeIsVariant
                | Self::TypeVariants
                | Self::TypeIsOpaque
                | Self::TypeIsOption
                | Self::TypeInner
                | Self::TypeIsArray
                | Self::TypeIsTuple
                | Self::TypeIsDict
                | Self::TypeIsPrimitive
                | Self::TypeHasDecl
                | Self::TypeCallDecl
                | Self::JsonDecode
                | Self::JsonEncode
        )
    }

    /// Which `_std/*.mjs` module file backs this function.
    #[must_use]
    pub const fn runtime_file(self) -> StdRuntimeFile {
        match self {
            Self::AsyncAll => StdRuntimeFile::Async,
            Self::JsonGetStr
            | Self::JsonParseRaw
            | Self::JsonStringifyRaw
            | Self::JsonIsSafeInt
            | Self::JsonDictEntries
            | Self::JsonDictFromEntries
            | Self::JsonArrPush
            | Self::JsonDictPut => StdRuntimeFile::Json,
            _ => StdRuntimeFile::Core,
        }
    }

    /// Exported symbol name inside `_std/core.mjs`, `_std/async.mjs`, or `_std/json_bridge.mjs`.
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
            Self::JsonGetStr => "$yuzu_Json_getStr",
            Self::JsonParseRaw => "$yuzu_Json_parseRaw",
            Self::JsonStringifyRaw => "$yuzu_Json_stringifyRaw",
            Self::JsonIsSafeInt => "$yuzu_Json_isSafeInt",
            Self::JsonDictEntries => "$yuzu_Json_dictEntries",
            Self::JsonDictFromEntries => "$yuzu_Json_dictFromEntries",
            Self::JsonArrPush => "$yuzu_Json_arrPush",
            Self::JsonDictPut => "$yuzu_Json_dictPut",
            _ => "$yuzu_comptime_only",
        }
    }
}
