//! Core identifier types, resolution results, and per-file / project output structures.

use std::borrow::Cow;

use yuzu_base::{FileId, FxIndexMap, FxIndexSet, Interner, Span, Symbol};
use yuzu_diagnostics::Diagnostic;
use yuzu_hir::{ExprId, ItemId, PatId, RowUseId, StmtId, TypeExprId, TypeParamKind, Visibility};
use yuzu_std::{StdBuiltinFn, StdBuiltinType};

/// Unique identifier for a module-level item definition across a compilation project.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DefId(pub u32);

/// Unique identifier for a local variable or parameter binding within a file.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LocalId(pub u32);

/// Unique identifier for a generic type or row parameter (`T`, `..R`, `comptime T: type`).
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeParamId(pub u32);

/// Enclosing module scope owner (either a file root or an inline `mod`).
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ScopeOwner {
    File(FileId),
    InlineMod(DefId),
}

/// Name of a module-level definition (`FileRoot` avoids synthesizing dummy interner symbols).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum DefName {
    Named(Symbol),
    FileRoot(FileId),
}

impl DefName {
    #[must_use]
    pub const fn symbol(self) -> Option<Symbol> {
        match self {
            Self::Named(sym) => Some(sym),
            Self::FileRoot(_) => None,
        }
    }

    #[must_use]
    pub fn display<'a>(self, interner: &'a Interner) -> Cow<'a, str> {
        match self {
            Self::Named(sym) => Cow::Borrowed(interner.resolve(sym)),
            Self::FileRoot(file) => Cow::Owned(format!("$file_{}", file.raw())),
        }
    }
}

/// Built-in primitive or prelude type.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum PrimTy {
    Unit,
    Never,
    Bool,
    Int,
    Float,
    BigInt,
    String,
    Array,
    Dict,
    Task,
    Option,
    Result,
}

/// Kind of module-level definition.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum DefKind {
    FileMod,
    Mod,
    Fn,
    ExternFn,
    Const,
    TypeAlias,
    OpaqueType,
    ExternType,
}

impl DefKind {
    /// Human-readable noun phrase for diagnostic messages.
    #[must_use]
    pub const fn describe(self) -> &'static str {
        match self {
            Self::FileMod | Self::Mod => "module",
            Self::Fn => "function",
            Self::ExternFn => "extern function",
            Self::Const => "constant",
            Self::TypeAlias => "type alias",
            Self::OpaqueType => "opaque type",
            Self::ExternType => "extern type",
        }
    }

    #[must_use]
    pub const fn is_type(self) -> bool {
        matches!(self, Self::TypeAlias | Self::OpaqueType | Self::ExternType)
    }

    #[must_use]
    pub const fn is_value(self) -> bool {
        matches!(self, Self::Fn | Self::ExternFn | Self::Const)
    }
}

/// Metadata stored for each resolved module-level definition.
#[derive(Clone, Debug)]
pub struct DefInfo {
    pub id: DefId,
    pub file: FileId,
    pub kind: DefKind,
    pub name: DefName,
    pub item_id: Option<ItemId>,
    pub visibility: Visibility,
    pub owner: ScopeOwner,
    pub span: Span,
}

/// Metadata stored for each generic type/row parameter.
#[derive(Clone, Debug)]
pub struct TypeParamInfo {
    pub id: TypeParamId,
    pub name: Symbol,
    pub kind: TypeParamKind,
    pub span: Span,
}

/// Metadata stored for each local variable or parameter.
#[derive(Clone, Debug)]
pub struct LocalInfo {
    pub id: LocalId,
    pub name: Symbol,
    pub is_mut: bool,
    pub span: Span,
}

/// Resolution target for any identifier or qualified path.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Res {
    Local(LocalId),
    Def(DefKind, DefId),
    TypeParam(TypeParamId),
    Prim(PrimTy),
    StdType(StdBuiltinType),
    StdFn(StdBuiltinFn),
    Error,
}

/// Single member entry in a module scope table.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct ModMember {
    pub kind: DefKind,
    pub def_id: DefId,
    pub visibility: Visibility,
    pub span: Span,
}

/// Member table keyed by enclosing [`ScopeOwner`].
pub type ModMembersMap = FxIndexMap<ScopeOwner, FxIndexMap<Symbol, ModMember>>;

/// Local `use` / `pub use` or cross-file `from "..." use` binding recorded for codegen.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Reexport {
    pub owner: ScopeOwner,
    pub target_kind: DefKind,
    pub target_id: DefId,
    pub alias: Symbol,
    pub visibility: Visibility,
    /// `Some(target_file)` if imported via `from "./..." use ...`.
    pub from_file: Option<FileId>,
    /// `true` if `from "./..." use Foo;` whole-file namespace import.
    pub is_namespace: bool,
}

/// Per-file name resolution tables.
#[derive(Clone, Debug)]
pub struct ResolvedFile {
    pub file: FileId,
    pub item_defs: FxIndexMap<ItemId, DefId>,
    pub extern_fn_defs: FxIndexMap<(ItemId, usize), DefId>,
    pub reexports: Vec<Reexport>,
    pub expr_res: FxIndexMap<ExprId, Res>,
    pub type_res: FxIndexMap<TypeExprId, Res>,
    /// Local variable in scope with the same name as a resolved type (type parameter, module/std
    /// type, or primitive) in type position. `yuzu_ty` prefers the local when it holds a
    /// compile-time `TypeVal` and falls back to `type_res`.
    pub type_local_candidates: FxIndexMap<TypeExprId, LocalId>,
    /// Unified resolution map for every `..R` row variable occurrence across types, calls, and effects.
    pub row_uses: FxIndexMap<RowUseId, TypeParamId>,
    pub try_catch_locals: FxIndexMap<ExprId, LocalId>,
    pub pat_locals: FxIndexMap<PatId, LocalId>,
    pub stmt_locals: FxIndexMap<StmtId, LocalId>,
    pub param_locals: FxIndexMap<(ItemId, usize), LocalId>,
    pub closure_param_locals: FxIndexMap<(ExprId, usize), LocalId>,
    pub assign_targets: FxIndexMap<StmtId, LocalId>,
    pub locals: Vec<LocalInfo>,
}

/// Complete resolved project (or single-file) resolution output.
#[derive(Clone, Debug)]
pub struct ResolvedProject {
    pub order: Vec<FileId>,
    pub defs: Vec<DefInfo>,
    pub file_root_defs: FxIndexMap<FileId, DefId>,
    pub extern_fn_sources: FxIndexMap<DefId, String>,
    pub type_params: Vec<TypeParamInfo>,
    pub item_type_params: FxIndexMap<DefId, Vec<TypeParamId>>,
    pub mod_members: ModMembersMap,
    pub files: FxIndexMap<FileId, ResolvedFile>,
    pub public_defs: FxIndexSet<DefId>,
    pub diagnostics: Vec<Diagnostic>,
}

impl ResolvedProject {
    /// Convenience accessor for a single resolved file.
    #[must_use]
    pub fn file(&self, file_id: FileId) -> Option<&ResolvedFile> {
        self.files.get(&file_id)
    }

    #[must_use]
    pub fn def(&self, id: DefId) -> &DefInfo {
        &self.defs[id.0 as usize]
    }

    #[must_use]
    pub fn type_param(&self, id: TypeParamId) -> &TypeParamInfo {
        &self.type_params[id.0 as usize]
    }
}

#[must_use]
pub(crate) fn lookup_prim_ty(name: &str) -> Option<PrimTy> {
    Some(match name {
        "Unit" => PrimTy::Unit,
        "Never" => PrimTy::Never,
        "Bool" => PrimTy::Bool,
        "Int" => PrimTy::Int,
        "Float" => PrimTy::Float,
        "BigInt" => PrimTy::BigInt,
        "String" => PrimTy::String,
        "Array" => PrimTy::Array,
        "Dict" => PrimTy::Dict,
        "Task" => PrimTy::Task,
        "Option" => PrimTy::Option,
        "Result" => PrimTy::Result,
        _ => return None,
    })
}
