//! Yuzu standard library metadata and JS runtime module registry (`_std/*.mjs`).

#![forbid(unsafe_code)]

pub const RUNTIME_MJS: &str = include_str!("../../../std/runtime/runtime.mjs");
pub const CORE_MJS: &str = include_str!("../../../std/runtime/core.mjs");
pub const ASYNC_MJS: &str = include_str!("../../../std/runtime/async.mjs");
pub const JSON_BRIDGE_MJS: &str = include_str!("../../../std/runtime/json_bridge.mjs");

/// Standard library modules importable via `from "std:<name>" use ...`.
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

/// Built-in standard library nominal/recursive types beyond `std:prelude` primitives.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum StdBuiltinType {
    Unknown,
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

/// Runtime helper modules emitted under `<outDir>/_std/`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StdRuntimeFile {
    Runtime,
    Core,
    Async,
    Json,
}

impl StdRuntimeFile {
    #[must_use]
    pub const fn all() -> &'static [Self] {
        &[Self::Runtime, Self::Core, Self::Async, Self::Json]
    }

    #[must_use]
    pub const fn file_name(self) -> &'static str {
        match self {
            Self::Runtime => "runtime.mjs",
            Self::Core => "core.mjs",
            Self::Async => "async.mjs",
            Self::Json => "json_bridge.mjs",
        }
    }

    /// Runtime files imported directly by `self`.
    #[must_use]
    pub const fn deps(self) -> &'static [Self] {
        match self {
            Self::Runtime | Self::Core => &[],
            Self::Async | Self::Json => &[Self::Runtime],
        }
    }
}

/// Expected argument count for a [`StdBuiltinFn`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum BuiltinArity {
    Exact(usize),
    AtLeast(usize),
}

impl BuiltinArity {
    #[must_use]
    pub const fn matches(self, count: usize) -> bool {
        match self {
            Self::Exact(n) => count == n,
            Self::AtLeast(min) => count >= min,
        }
    }
}

/// Declarative compile-time and runtime metadata for a [`StdBuiltinFn`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct StdBuiltinMeta {
    pub arity: BuiltinArity,
    pub is_comptime_only: bool,
    pub is_ctfe_pure: bool,
    pub takes_type_arg0: bool,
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
    CompileError,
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

    #[must_use]
    pub const fn meta(self) -> StdBuiltinMeta {
        match self {
            Self::IntDiv | Self::IntRem | Self::StringContains | Self::ArrayGet => StdBuiltinMeta {
                arity: BuiltinArity::Exact(2),
                is_comptime_only: false,
                is_ctfe_pure: true,
                takes_type_arg0: false,
            },
            Self::StringLen | Self::ArrayLen => StdBuiltinMeta {
                arity: BuiltinArity::Exact(1),
                is_comptime_only: false,
                is_ctfe_pure: true,
                takes_type_arg0: false,
            },
            Self::DictEmpty => StdBuiltinMeta {
                arity: BuiltinArity::Exact(0),
                is_comptime_only: false,
                is_ctfe_pure: false,
                takes_type_arg0: false,
            },
            Self::DictGet => StdBuiltinMeta {
                arity: BuiltinArity::Exact(2),
                is_comptime_only: false,
                is_ctfe_pure: false,
                takes_type_arg0: false,
            },
            Self::DictSet => StdBuiltinMeta {
                arity: BuiltinArity::Exact(3),
                is_comptime_only: false,
                is_ctfe_pure: false,
                takes_type_arg0: false,
            },
            Self::AsyncAll => StdBuiltinMeta {
                arity: BuiltinArity::Exact(1),
                is_comptime_only: false,
                is_ctfe_pure: false,
                takes_type_arg0: false,
            },
            Self::CompileError => StdBuiltinMeta {
                arity: BuiltinArity::Exact(1),
                is_comptime_only: true,
                is_ctfe_pure: true,
                takes_type_arg0: false,
            },
            Self::TypeIsRecord
            | Self::TypeFields
            | Self::TypeIsVariant
            | Self::TypeVariants
            | Self::TypeIsOpaque
            | Self::TypeIsOption
            | Self::TypeInner
            | Self::TypeIsArray
            | Self::TypeIsTuple
            | Self::TypeIsDict
            | Self::TypeIsPrimitive => StdBuiltinMeta {
                arity: BuiltinArity::Exact(1),
                is_comptime_only: true,
                is_ctfe_pure: true,
                takes_type_arg0: true,
            },
            Self::TypeHasDecl => StdBuiltinMeta {
                arity: BuiltinArity::Exact(2),
                is_comptime_only: true,
                is_ctfe_pure: true,
                takes_type_arg0: true,
            },
            Self::TypeCallDecl => StdBuiltinMeta {
                arity: BuiltinArity::AtLeast(2),
                is_comptime_only: true,
                is_ctfe_pure: true,
                takes_type_arg0: true,
            },
            Self::JsonDecode | Self::JsonEncode => StdBuiltinMeta {
                arity: BuiltinArity::Exact(1),
                is_comptime_only: true,
                is_ctfe_pure: false,
                takes_type_arg0: false,
            },
            Self::JsonGetStr | Self::JsonArrPush => StdBuiltinMeta {
                arity: BuiltinArity::Exact(2),
                is_comptime_only: false,
                is_ctfe_pure: false,
                takes_type_arg0: false,
            },
            Self::JsonParseRaw
            | Self::JsonStringifyRaw
            | Self::JsonIsSafeInt
            | Self::JsonDictEntries
            | Self::JsonDictFromEntries => StdBuiltinMeta {
                arity: BuiltinArity::Exact(1),
                is_comptime_only: false,
                is_ctfe_pure: false,
                takes_type_arg0: false,
            },
            Self::JsonDictPut => StdBuiltinMeta {
                arity: BuiltinArity::Exact(3),
                is_comptime_only: false,
                is_ctfe_pure: false,
                takes_type_arg0: false,
            },
        }
    }

    #[must_use]
    pub const fn is_comptime_only(self) -> bool {
        self.meta().is_comptime_only
    }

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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runtime_file_deps_and_names_are_consistent() {
        assert_eq!(StdRuntimeFile::Runtime.file_name(), "runtime.mjs");
        assert_eq!(StdRuntimeFile::Core.file_name(), "core.mjs");
        assert_eq!(StdRuntimeFile::Async.file_name(), "async.mjs");
        assert_eq!(StdRuntimeFile::Json.file_name(), "json_bridge.mjs");
        assert!(
            StdRuntimeFile::Async
                .deps()
                .contains(&StdRuntimeFile::Runtime)
        );
        assert!(
            StdRuntimeFile::Json
                .deps()
                .contains(&StdRuntimeFile::Runtime)
        );
        assert!(StdRuntimeFile::Runtime.deps().is_empty());
    }

    #[test]
    fn builtin_meta_matches_arity_and_ctfe_classification() {
        assert!(StdBuiltinFn::TypeIsRecord.meta().takes_type_arg0);
        assert_eq!(
            StdBuiltinFn::TypeCallDecl.meta().arity,
            BuiltinArity::AtLeast(2)
        );
        assert!(StdBuiltinFn::TypeCallDecl.meta().arity.matches(2));
        assert!(StdBuiltinFn::TypeCallDecl.meta().arity.matches(4));
        assert!(!StdBuiltinFn::TypeCallDecl.meta().arity.matches(1));
        assert!(StdBuiltinFn::TypeCallDecl.is_comptime_only());
        assert!(!StdBuiltinFn::IntDiv.is_comptime_only());
        assert!(StdBuiltinFn::IntDiv.meta().is_ctfe_pure);
        assert!(!StdBuiltinFn::DictEmpty.meta().is_ctfe_pure);
        assert!(!StdBuiltinFn::DictGet.meta().is_ctfe_pure);
        assert!(!StdBuiltinFn::DictSet.meta().is_ctfe_pure);
        assert!(!StdBuiltinFn::AsyncAll.meta().is_ctfe_pure);
    }
}
