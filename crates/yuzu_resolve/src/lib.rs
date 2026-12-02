//! Name resolution, multi-file import DAG, lexical inline `mod` scoping, type parameters,
//! visibility, and Private-in-Public (`E0208`) enforcement.
//!
//! # Preconditions
//! - Depends only on `yuzu_base`, `yuzu_diagnostics`, `yuzu_hir`, and `yuzu_std`.
//!
//! # Postconditions
//! - Every path expression, path type, row tail, pattern identifier, and assignment target is
//!   mapped to a concrete [`Res`], [`LocalId`], or [`TypeParamId`] (or `Res::Error` on recovery).
//! - Cross-file imports obey strict DAG ordering (dependencies before dependents), `pub`
//!   visibility, and Private-in-Public (`E0208`) rules.

#![forbid(unsafe_code)]

pub mod graph;

use yuzu_base::{
    FileId, FxIndexMap, FxIndexSet, Interner, Span, Symbol, fx_index_map, fx_index_set,
};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::*;
pub use yuzu_std::{StdBuiltinFn, StdBuiltinType, StdModule, StdRuntimeFile};

pub use graph::{
    ImportEdge, SpecifierKind, classify_specifier, is_known_std_module, topo_sort_files,
};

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

/// Metadata stored for each resolved module-level definition.
#[derive(Clone, Debug)]
pub struct DefInfo {
    pub id: DefId,
    pub file: FileId,
    pub kind: DefKind,
    pub name: Symbol,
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
    pub row_tail_res: FxIndexMap<TypeExprId, TypeParamId>,
    pub type_arg_row_res: FxIndexMap<(TypeExprId, usize), TypeParamId>,
    pub call_type_arg_row_res: FxIndexMap<(ExprId, usize), TypeParamId>,
    pub fn_effect_row_res: FxIndexMap<(ItemId, usize), TypeParamId>,
    pub extern_fn_effect_row_res: FxIndexMap<(ItemId, usize, usize), TypeParamId>,
    pub type_effect_row_res: FxIndexMap<(TypeExprId, usize), TypeParamId>,
    pub closure_effect_row_res: FxIndexMap<(ExprId, usize), TypeParamId>,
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
}

/// Resolve a single standalone [`ModuleHir`] (convenience wrapper over [`resolve_project`]).
#[must_use]
pub fn resolve_module(hir: &ModuleHir, interner: &mut Interner) -> ResolvedProject {
    let mut hirs = fx_index_map();
    hirs.insert(hir.file, hir);
    let order = vec![hir.file];
    let imports = fx_index_map();
    resolve_project(&hirs, &order, &imports, interner)
}

/// Resolve all files in `order` (dependencies before dependents).
///
/// `import_map` maps `(importing_file, raw_specifier_string)` to target [`FileId`] for local
/// `.yuzu` imports already loaded by the driver.
#[must_use]
pub fn resolve_project(
    hirs: &FxIndexMap<FileId, &ModuleHir>,
    order: &[FileId],
    import_map: &FxIndexMap<(FileId, String), FileId>,
    interner: &mut Interner,
) -> ResolvedProject {
    let mut state = ProjectState {
        defs: Vec::new(),
        file_root_defs: fx_index_map(),
        extern_fn_sources: fx_index_map(),
        type_params: Vec::new(),
        item_type_params: fx_index_map(),
        mod_members: fx_index_map(),
        std_mods: fx_index_map(),
        std_types: fx_index_map(),
        std_fns: fx_index_map(),
        files: fx_index_map(),
        diagnostics: Vec::new(),
    };

    // Allocate a FileMod root DefId for every file in order
    for &file_id in order {
        let root_sym = interner.intern(&format!("$file_{}", file_id.raw()));
        let id = DefId(u32::try_from(state.defs.len()).unwrap_or(u32::MAX));
        let span = Span::new(file_id, yuzu_base::TextRange::new(0.into(), 0.into()));
        state.defs.push(DefInfo {
            id,
            file: file_id,
            kind: DefKind::FileMod,
            name: root_sym,
            item_id: None,
            visibility: Visibility::Public,
            owner: ScopeOwner::File(file_id),
            span,
        });
        state.file_root_defs.insert(file_id, id);
        state
            .mod_members
            .entry(ScopeOwner::File(file_id))
            .or_insert_with(fx_index_map);
    }

    // Resolve each file in topological order (deps are fully populated before dependents run)
    for &file_id in order {
        let Some(&hir) = hirs.get(&file_id) else {
            continue;
        };
        let mut r = FileResolver {
            hir,
            interner,
            import_map,
            state: &mut state,
            item_defs: fx_index_map(),
            extern_fn_defs: fx_index_map(),
            reexports: Vec::new(),
            expr_res: fx_index_map(),
            type_res: fx_index_map(),
            row_tail_res: fx_index_map(),
            type_arg_row_res: fx_index_map(),
            call_type_arg_row_res: fx_index_map(),
            fn_effect_row_res: fx_index_map(),
            extern_fn_effect_row_res: fx_index_map(),
            type_effect_row_res: fx_index_map(),
            closure_effect_row_res: fx_index_map(),
            try_catch_locals: fx_index_map(),
            pat_locals: fx_index_map(),
            stmt_locals: fx_index_map(),
            param_locals: fx_index_map(),
            closure_param_locals: fx_index_map(),
            assign_targets: fx_index_map(),
            locals: Vec::new(),
            scope_stack: vec![ScopeOwner::File(file_id)],
            local_scopes: Vec::new(),
            type_param_scopes: Vec::new(),
            comptime_type_locals: fx_index_set(),
            comptime_meta_locals: fx_index_set(),
        };

        // Pass 1: collect all module-level items recursively
        r.collect_items(&hir.root_items, ScopeOwner::File(file_id));
        // Pass 2: process `from ... use` first, then converge local `use` / `pub use` to fixed point
        r.process_uses_fixed_point(&hir.root_items, ScopeOwner::File(file_id));
        // Pass 3: resolve all item bodies, signatures, and type annotations
        r.resolve_items(&hir.root_items);

        let resolved_file = ResolvedFile {
            file: file_id,
            item_defs: r.item_defs,
            extern_fn_defs: r.extern_fn_defs,
            reexports: r.reexports,
            expr_res: r.expr_res,
            type_res: r.type_res,
            row_tail_res: r.row_tail_res,
            type_arg_row_res: r.type_arg_row_res,
            call_type_arg_row_res: r.call_type_arg_row_res,
            fn_effect_row_res: r.fn_effect_row_res,
            extern_fn_effect_row_res: r.extern_fn_effect_row_res,
            type_effect_row_res: r.type_effect_row_res,
            closure_effect_row_res: r.closure_effect_row_res,
            try_catch_locals: r.try_catch_locals,
            pat_locals: r.pat_locals,
            stmt_locals: r.stmt_locals,
            param_locals: r.param_locals,
            closure_param_locals: r.closure_param_locals,
            assign_targets: r.assign_targets,
            locals: r.locals,
        };
        state.files.insert(file_id, resolved_file);
    }

    // Pass 4: compute publicly reachable definitions & enforce Private-in-Public (`E0208`)
    let public_defs = compute_public_defs(order, &state.mod_members, &state.defs);
    let mut pip_diags = Vec::new();
    check_private_in_public(hirs, order, &state, &public_defs, interner, &mut pip_diags);
    state.diagnostics.extend(pip_diags);

    ResolvedProject {
        order: order.to_vec(),
        defs: state.defs,
        file_root_defs: state.file_root_defs,
        extern_fn_sources: state.extern_fn_sources,
        type_params: state.type_params,
        item_type_params: state.item_type_params,
        mod_members: state.mod_members,
        files: state.files,
        public_defs,
        diagnostics: state.diagnostics,
    }
}

#[derive(Copy, Clone, Debug)]
struct StdBinding<T> {
    item: T,
    visibility: Visibility,
    span: Span,
}

#[derive(Copy, Clone, Debug)]
enum ResolvedTarget {
    Def(DefKind, DefId),
    StdMod(StdModule),
    StdType(StdBuiltinType),
    StdFn(StdBuiltinFn),
}

struct ProjectState {
    defs: Vec<DefInfo>,
    file_root_defs: FxIndexMap<FileId, DefId>,
    extern_fn_sources: FxIndexMap<DefId, String>,
    type_params: Vec<TypeParamInfo>,
    item_type_params: FxIndexMap<DefId, Vec<TypeParamId>>,
    mod_members: ModMembersMap,
    std_mods: FxIndexMap<ScopeOwner, FxIndexMap<Symbol, StdBinding<StdModule>>>,
    std_types: FxIndexMap<ScopeOwner, FxIndexMap<Symbol, StdBinding<StdBuiltinType>>>,
    std_fns: FxIndexMap<ScopeOwner, FxIndexMap<Symbol, StdBinding<StdBuiltinFn>>>,
    files: FxIndexMap<FileId, ResolvedFile>,
    diagnostics: Vec<Diagnostic>,
}

struct FileResolver<'a> {
    hir: &'a ModuleHir,
    interner: &'a Interner,
    import_map: &'a FxIndexMap<(FileId, String), FileId>,
    state: &'a mut ProjectState,
    item_defs: FxIndexMap<ItemId, DefId>,
    extern_fn_defs: FxIndexMap<(ItemId, usize), DefId>,
    reexports: Vec<Reexport>,
    expr_res: FxIndexMap<ExprId, Res>,
    type_res: FxIndexMap<TypeExprId, Res>,
    row_tail_res: FxIndexMap<TypeExprId, TypeParamId>,
    type_arg_row_res: FxIndexMap<(TypeExprId, usize), TypeParamId>,
    call_type_arg_row_res: FxIndexMap<(ExprId, usize), TypeParamId>,
    fn_effect_row_res: FxIndexMap<(ItemId, usize), TypeParamId>,
    extern_fn_effect_row_res: FxIndexMap<(ItemId, usize, usize), TypeParamId>,
    type_effect_row_res: FxIndexMap<(TypeExprId, usize), TypeParamId>,
    closure_effect_row_res: FxIndexMap<(ExprId, usize), TypeParamId>,
    try_catch_locals: FxIndexMap<ExprId, LocalId>,
    pat_locals: FxIndexMap<PatId, LocalId>,
    stmt_locals: FxIndexMap<StmtId, LocalId>,
    param_locals: FxIndexMap<(ItemId, usize), LocalId>,
    closure_param_locals: FxIndexMap<(ExprId, usize), LocalId>,
    assign_targets: FxIndexMap<StmtId, LocalId>,
    locals: Vec<LocalInfo>,
    /// Stack of enclosing scopes (`File(id)`, outer inline `mod` -> inner inline `mod`).
    scope_stack: Vec<ScopeOwner>,
    /// Stack of block-level local variable scopes.
    local_scopes: Vec<FxIndexMap<Symbol, LocalId>>,
    /// Stack of generic type/row parameter scopes.
    type_param_scopes: Vec<FxIndexMap<Symbol, TypeParamId>>,
    /// Locals bound to compile-time `type` values (e.g. `let Inner = Type::inner(T);`,
    /// `let FieldTy = f.ty;`, or `let Payload = v.payloadTy;`) that legitimately
    /// shadow module-level types in type position.
    comptime_type_locals: FxIndexSet<LocalId>,
    /// Locals bound to compile-time reflection metadata entries from `comptime for f in Type::fields(T)`
    /// or `comptime for v in Type::variants(T)` (so only their `.ty` / `.payloadTy` fields produce
    /// compile-time type values, never runtime records).
    comptime_meta_locals: FxIndexSet<LocalId>,
}

impl FileResolver<'_> {
    fn alloc_def(
        &mut self,
        kind: DefKind,
        name: Symbol,
        item_id: ItemId,
        visibility: Visibility,
        owner: ScopeOwner,
    ) -> DefId {
        let id = DefId(u32::try_from(self.state.defs.len()).unwrap_or(u32::MAX));
        let span = self.hir.source_map.item_span(item_id);
        self.state.defs.push(DefInfo {
            id,
            file: self.hir.file,
            kind,
            name,
            item_id: Some(item_id),
            visibility,
            owner,
            span,
        });
        self.item_defs.insert(item_id, id);

        let members = self
            .state
            .mod_members
            .entry(owner)
            .or_insert_with(fx_index_map);
        if let Some(prev) = members.get(&name) {
            let prev_span = prev.span;
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0202,
                    format!(
                        "duplicate definition `{}` in module",
                        self.interner.resolve(name)
                    ),
                )
                .with_primary_label(span, "redefined here")
                .with_secondary_label(prev_span, "first defined here"),
            );
        } else {
            members.insert(
                name,
                ModMember {
                    kind,
                    def_id: id,
                    visibility,
                    span,
                },
            );
        }
        id
    }

    fn alloc_type_params(&mut self, def_id: DefId, params: &[TypeParam]) {
        if params.is_empty() {
            return;
        }
        let mut ids = Vec::with_capacity(params.len());
        let mut seen: FxIndexMap<Symbol, Span> = fx_index_map();
        for tp in params {
            let span = Span::new(self.hir.file, tp.range);
            if let Some(&prev_span) = seen.get(&tp.name) {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0202,
                        format!(
                            "duplicate type parameter `{}`",
                            self.interner.resolve(tp.name)
                        ),
                    )
                    .with_primary_label(span, "redeclared here")
                    .with_secondary_label(prev_span, "first declared here"),
                );
            } else {
                seen.insert(tp.name, span);
            }
            let tp_id =
                TypeParamId(u32::try_from(self.state.type_params.len()).unwrap_or(u32::MAX));
            self.state.type_params.push(TypeParamInfo {
                id: tp_id,
                name: tp.name,
                kind: tp.kind,
                span,
            });
            ids.push(tp_id);
        }
        self.state.item_type_params.insert(def_id, ids);
    }

    fn push_type_params(&mut self, def_id: DefId) -> bool {
        let Some(tp_ids) = self.state.item_type_params.get(&def_id).cloned() else {
            return false;
        };
        let mut scope = fx_index_map();
        for tp_id in tp_ids {
            let info = &self.state.type_params[tp_id.0 as usize];
            scope.insert(info.name, tp_id);
        }
        self.type_param_scopes.push(scope);
        true
    }

    fn lookup_type_param(&self, sym: Symbol) -> Option<TypeParamId> {
        for scope in self.type_param_scopes.iter().rev() {
            if let Some(&tp_id) = scope.get(&sym) {
                return Some(tp_id);
            }
        }
        None
    }

    fn alloc_local(&mut self, name: Symbol, is_mut: bool, span: Span) -> LocalId {
        let id = LocalId(u32::try_from(self.locals.len()).unwrap_or(u32::MAX));
        self.locals.push(LocalInfo {
            id,
            name,
            is_mut,
            span,
        });
        if let Some(scope) = self.local_scopes.last_mut() {
            scope.insert(name, id);
        }
        id
    }

    fn collect_items(&mut self, items: &[ItemId], owner: ScopeOwner) {
        self.state
            .mod_members
            .entry(owner)
            .or_insert_with(fx_index_map);
        for &item_id in items {
            let item = &self.hir.items[item_id];
            match &item.kind {
                ItemKind::Mod(m) => {
                    if let Some(name) = m.name {
                        let mod_def =
                            self.alloc_def(DefKind::Mod, name, item_id, item.visibility, owner);
                        self.collect_items(&m.items, ScopeOwner::InlineMod(mod_def));
                    }
                }
                ItemKind::Fn(f) => {
                    if let Some(name) = f.name {
                        let def_id =
                            self.alloc_def(DefKind::Fn, name, item_id, item.visibility, owner);
                        self.alloc_type_params(def_id, &f.sig.type_params);
                    }
                }
                ItemKind::Const(c) => {
                    if let Some(name) = c.name {
                        self.alloc_def(DefKind::Const, name, item_id, item.visibility, owner);
                    }
                }
                ItemKind::TypeAlias(t) => {
                    if let Some(name) = t.name {
                        let def_id = self.alloc_def(
                            DefKind::TypeAlias,
                            name,
                            item_id,
                            item.visibility,
                            owner,
                        );
                        self.alloc_type_params(def_id, &t.type_params);
                    }
                }
                ItemKind::OpaqueType(o) => {
                    if let Some(name) = o.name {
                        let def_id = self.alloc_def(
                            DefKind::OpaqueType,
                            name,
                            item_id,
                            item.visibility,
                            owner,
                        );
                        self.alloc_type_params(def_id, &o.type_params);
                    }
                }
                ItemKind::ExternType(e) => {
                    if let Some(name) = e.name {
                        let def_id = self.alloc_def(
                            DefKind::ExternType,
                            name,
                            item_id,
                            item.visibility,
                            owner,
                        );
                        self.alloc_type_params(def_id, &e.type_params);
                    }
                }
                ItemKind::ExternBlock(eb) => {
                    let span = self.hir.source_map.item_span(item_id);
                    let valid_spec = matches!(classify_specifier(&eb.from), SpecifierKind::Npm(_))
                        || ((eb.from.starts_with("./") || eb.from.starts_with("../"))
                            && (eb.from.ends_with(".mjs") || eb.from.ends_with(".js")));
                    if !valid_spec {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0003,
                                format!("invalid extern module specifier `{}`", eb.from),
                            )
                            .with_primary_label(
                                span,
                                "expected `npm:<pkg>` or relative `.mjs` specifier",
                            ),
                        );
                    }
                    for (idx, efn) in eb.fns.iter().enumerate() {
                        let Some(name) = efn.name else {
                            continue;
                        };
                        let efn_span = Span::new(self.hir.file, efn.range);
                        let id = DefId(u32::try_from(self.state.defs.len()).unwrap_or(u32::MAX));
                        self.state.defs.push(DefInfo {
                            id,
                            file: self.hir.file,
                            kind: DefKind::ExternFn,
                            name,
                            item_id: Some(item_id),
                            visibility: efn.visibility,
                            owner,
                            span: efn_span,
                        });
                        self.extern_fn_defs.insert((item_id, idx), id);
                        self.state.extern_fn_sources.insert(id, eb.from.clone());
                        self.alloc_type_params(id, &efn.sig.type_params);

                        let members = self
                            .state
                            .mod_members
                            .entry(owner)
                            .or_insert_with(fx_index_map);
                        if let Some(prev) = members.get(&name) {
                            let prev_span = prev.span;
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0202,
                                    format!(
                                        "duplicate definition `{}` in module",
                                        self.interner.resolve(name)
                                    ),
                                )
                                .with_primary_label(efn_span, "redefined here")
                                .with_secondary_label(prev_span, "first defined here"),
                            );
                        } else {
                            members.insert(
                                name,
                                ModMember {
                                    kind: DefKind::ExternFn,
                                    def_id: id,
                                    visibility: efn.visibility,
                                    span: efn_span,
                                },
                            );
                        }
                    }
                }
                ItemKind::Use(_) => {}
            }
        }
    }

    fn existing_binding_span(&self, owner: ScopeOwner, alias: Symbol) -> Option<Span> {
        if let Some(m) = self
            .state
            .mod_members
            .get(&owner)
            .and_then(|m| m.get(&alias))
        {
            return Some(m.span);
        }
        if let Some(b) = self.state.std_mods.get(&owner).and_then(|m| m.get(&alias)) {
            return Some(b.span);
        }
        if let Some(b) = self.state.std_types.get(&owner).and_then(|m| m.get(&alias)) {
            return Some(b.span);
        }
        if let Some(b) = self.state.std_fns.get(&owner).and_then(|m| m.get(&alias)) {
            return Some(b.span);
        }
        None
    }

    fn emit_duplicate_binding(&mut self, alias: Symbol, span: Span, prev_span: Span) {
        self.state.diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0202,
                format!(
                    "duplicate binding `{}` in module scope",
                    self.interner.resolve(alias)
                ),
            )
            .with_primary_label(span, "re-imported here")
            .with_secondary_label(prev_span, "first defined here"),
        );
    }

    fn insert_std_mod(
        &mut self,
        owner: ScopeOwner,
        alias: Symbol,
        std_mod: StdModule,
        visibility: Visibility,
        span: Span,
    ) {
        if let Some(prev_span) = self.existing_binding_span(owner, alias) {
            self.emit_duplicate_binding(alias, span, prev_span);
            return;
        }
        self.state
            .std_mods
            .entry(owner)
            .or_insert_with(fx_index_map)
            .insert(
                alias,
                StdBinding {
                    item: std_mod,
                    visibility,
                    span,
                },
            );
    }

    fn insert_std_type(
        &mut self,
        owner: ScopeOwner,
        alias: Symbol,
        std_ty: StdBuiltinType,
        visibility: Visibility,
        span: Span,
    ) {
        if let Some(prev_span) = self.existing_binding_span(owner, alias) {
            self.emit_duplicate_binding(alias, span, prev_span);
            return;
        }
        self.state
            .std_types
            .entry(owner)
            .or_insert_with(fx_index_map)
            .insert(
                alias,
                StdBinding {
                    item: std_ty,
                    visibility,
                    span,
                },
            );
    }

    fn insert_std_fn(
        &mut self,
        owner: ScopeOwner,
        alias: Symbol,
        std_fn: StdBuiltinFn,
        visibility: Visibility,
        span: Span,
    ) {
        if let Some(prev_span) = self.existing_binding_span(owner, alias) {
            self.emit_duplicate_binding(alias, span, prev_span);
            return;
        }
        self.state
            .std_fns
            .entry(owner)
            .or_insert_with(fx_index_map)
            .insert(
                alias,
                StdBinding {
                    item: std_fn,
                    visibility,
                    span,
                },
            );
    }

    fn insert_use_binding(&mut self, reexport: Reexport, span: Span) {
        if let Some(prev_span) = self.existing_binding_span(reexport.owner, reexport.alias) {
            self.emit_duplicate_binding(reexport.alias, span, prev_span);
        } else {
            let members = self
                .state
                .mod_members
                .entry(reexport.owner)
                .or_insert_with(fx_index_map);
            members.insert(
                reexport.alias,
                ModMember {
                    kind: reexport.target_kind,
                    def_id: reexport.target_id,
                    visibility: reexport.visibility,
                    span,
                },
            );
            self.reexports.push(reexport);
        }
    }

    fn process_uses_fixed_point(&mut self, items: &[ItemId], owner: ScopeOwner) {
        // First process all external `from "..." use ...` declarations across all inline mods.
        self.process_external_uses(items, owner);
        // Then converge local `use` / `pub use` to a fixed point so forward declarations across
        // sibling or nested inline modules resolve regardless of declaration order.
        let mut resolved_bindings: FxIndexSet<(ItemId, usize)> = fx_index_set();
        loop {
            let mut progress = false;
            self.process_local_uses(items, owner, &mut resolved_bindings, false, &mut progress);
            if !progress {
                break;
            }
        }
        // Final diagnostic pass for any still-unresolved local `use` bindings.
        let mut dummy_progress = false;
        self.process_local_uses(
            items,
            owner,
            &mut resolved_bindings,
            true,
            &mut dummy_progress,
        );
    }

    fn process_external_uses(&mut self, items: &[ItemId], owner: ScopeOwner) {
        for &item_id in items {
            let item = &self.hir.items[item_id];
            match &item.kind {
                ItemKind::Mod(m) => {
                    if let Some(&mod_def) = self.item_defs.get(&item_id) {
                        self.scope_stack.push(ScopeOwner::InlineMod(mod_def));
                        self.process_external_uses(&m.items, ScopeOwner::InlineMod(mod_def));
                        self.scope_stack.pop();
                    }
                }
                ItemKind::Use(u) => {
                    let Some(from) = &u.from else {
                        continue;
                    };
                    let spec = &from.specifier;
                    let spec_span = Span::new(self.hir.file, from.range);
                    match classify_specifier(spec) {
                        SpecifierKind::Npm(_) => {
                            self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0205,
                                        format!(
                                            "`npm:` specifier `{spec}` is only allowed in `extern` blocks"
                                        ),
                                    )
                                    .with_primary_label(spec_span, "use `from \"npm:...\" extern { ... }` instead"),
                                );
                        }
                        SpecifierKind::Std(mod_name) => {
                            let Some(std_mod) = StdModule::from_name(mod_name) else {
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0204,
                                        format!("unknown standard library module `std:{mod_name}`"),
                                    )
                                    .with_primary_label(spec_span, "unknown `std:` module"),
                                );
                                continue;
                            };
                            for binding in &u.bindings {
                                let bspan = Span::new(self.hir.file, binding.range);
                                if binding.is_namespace {
                                    let orig_opt =
                                        binding.path.first().map(|&s| self.interner.resolve(s));
                                    if let Some(orig) = orig_opt
                                        && let Some(ty) = StdBuiltinType::lookup(std_mod, orig)
                                    {
                                        self.insert_std_type(
                                            owner,
                                            binding.alias,
                                            ty,
                                            item.visibility,
                                            bspan,
                                        );
                                    } else if let Some(orig) = orig_opt
                                        && let Some(func) =
                                            StdBuiltinFn::lookup_in_std(std_mod, orig)
                                    {
                                        self.insert_std_fn(
                                            owner,
                                            binding.alias,
                                            func,
                                            item.visibility,
                                            bspan,
                                        );
                                    } else {
                                        self.insert_std_mod(
                                            owner,
                                            binding.alias,
                                            std_mod,
                                            item.visibility,
                                            bspan,
                                        );
                                    }
                                } else if binding.path.len() == 1 {
                                    let orig = self.interner.resolve(binding.path[0]);
                                    if let Some(ty) = StdBuiltinType::lookup(std_mod, orig) {
                                        self.insert_std_type(
                                            owner,
                                            binding.alias,
                                            ty,
                                            item.visibility,
                                            bspan,
                                        );
                                    } else if let Some(func) =
                                        StdBuiltinFn::lookup_in_std(std_mod, orig)
                                    {
                                        self.insert_std_fn(
                                            owner,
                                            binding.alias,
                                            func,
                                            item.visibility,
                                            bspan,
                                        );
                                    } else {
                                        self.state.diagnostics.push(
                                            Diagnostic::error(
                                                ErrorCode::E0200,
                                                format!("`{orig}` not found in `std:{mod_name}`"),
                                            )
                                            .with_primary_label(
                                                bspan,
                                                "unresolved standard library item",
                                            ),
                                        );
                                    }
                                } else {
                                    let full: Vec<&str> = binding
                                        .path
                                        .iter()
                                        .map(|s| self.interner.resolve(*s))
                                        .collect();
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0200,
                                            format!(
                                                "`{}` not found in `std:{mod_name}`",
                                                full.join("::")
                                            ),
                                        )
                                        .with_primary_label(
                                            bspan,
                                            "unresolved standard library item",
                                        ),
                                    );
                                }
                            }
                        }
                        SpecifierKind::Invalid => {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0003,
                                    format!("invalid module specifier `{spec}`"),
                                )
                                .with_primary_label(
                                    spec_span,
                                    "expected `./*.yuzu`, `../*.yuzu`, `#/*.yuzu`, or `std:*`",
                                ),
                            );
                        }
                        SpecifierKind::Relative(_) | SpecifierKind::Rooted(_) => {
                            let Some(&target_file) =
                                self.import_map.get(&(self.hir.file, spec.clone()))
                            else {
                                // Driver already emits E0001 if file failed to load, or emit E0003 if standalone
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0001,
                                        format!("cannot resolve module file `{spec}`"),
                                    )
                                    .with_primary_label(spec_span, "module file not found"),
                                );
                                continue;
                            };
                            for binding in &u.bindings {
                                let bspan = Span::new(self.hir.file, binding.range);
                                if binding.is_namespace {
                                    if let Some(&root_def) =
                                        self.state.file_root_defs.get(&target_file)
                                    {
                                        self.insert_use_binding(
                                            Reexport {
                                                owner,
                                                target_kind: DefKind::FileMod,
                                                target_id: root_def,
                                                alias: binding.alias,
                                                visibility: item.visibility,
                                                from_file: Some(target_file),
                                                is_namespace: true,
                                            },
                                            bspan,
                                        );
                                    }
                                } else if let Some(target) =
                                    self.resolve_in_external_file(target_file, &binding.path, bspan)
                                {
                                    match target {
                                        ResolvedTarget::Def(kind, target_id) => {
                                            let (from_file, is_namespace) = if kind
                                                == DefKind::FileMod
                                            {
                                                (
                                                    Some(
                                                        self.state.defs[target_id.0 as usize].file,
                                                    ),
                                                    true,
                                                )
                                            } else {
                                                (Some(target_file), false)
                                            };
                                            self.insert_use_binding(
                                                Reexport {
                                                    owner,
                                                    target_kind: kind,
                                                    target_id,
                                                    alias: binding.alias,
                                                    visibility: item.visibility,
                                                    from_file,
                                                    is_namespace,
                                                },
                                                bspan,
                                            );
                                        }
                                        ResolvedTarget::StdMod(m) => {
                                            self.insert_std_mod(
                                                owner,
                                                binding.alias,
                                                m,
                                                item.visibility,
                                                bspan,
                                            );
                                        }
                                        ResolvedTarget::StdType(t) => {
                                            self.insert_std_type(
                                                owner,
                                                binding.alias,
                                                t,
                                                item.visibility,
                                                bspan,
                                            );
                                        }
                                        ResolvedTarget::StdFn(f) => {
                                            self.insert_std_fn(
                                                owner,
                                                binding.alias,
                                                f,
                                                item.visibility,
                                                bspan,
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn process_local_uses(
        &mut self,
        items: &[ItemId],
        owner: ScopeOwner,
        resolved_bindings: &mut FxIndexSet<(ItemId, usize)>,
        emit_errors: bool,
        progress: &mut bool,
    ) {
        for &item_id in items {
            let item = &self.hir.items[item_id];
            match &item.kind {
                ItemKind::Mod(m) => {
                    if let Some(&mod_def) = self.item_defs.get(&item_id) {
                        self.scope_stack.push(ScopeOwner::InlineMod(mod_def));
                        self.process_local_uses(
                            &m.items,
                            ScopeOwner::InlineMod(mod_def),
                            resolved_bindings,
                            emit_errors,
                            progress,
                        );
                        self.scope_stack.pop();
                    }
                }
                ItemKind::Use(u) if u.from.is_none() => {
                    // Local `use` / `pub use` starting from current lexical scope
                    for (idx, binding) in u.bindings.iter().enumerate() {
                        if resolved_bindings.contains(&(item_id, idx)) {
                            continue;
                        }
                        let bspan = Span::new(self.hir.file, binding.range);
                        let diag_mark = self.state.diagnostics.len();
                        let res = self.resolve_use_target(&binding.path, bspan);
                        if !emit_errors && res.is_none() {
                            self.state.diagnostics.truncate(diag_mark);
                            continue;
                        }
                        if let Some((target, target_vis, def_span)) = res {
                            resolved_bindings.insert((item_id, idx));
                            *progress = true;
                            // Disallow `pub use` of a private item in the same scope
                            if item.visibility == Visibility::Public
                                && target_vis == Visibility::Private
                            {
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0208,
                                        format!(
                                            "cannot re-export private item `{}` with `pub use`",
                                            self.interner.resolve(binding.alias)
                                        ),
                                    )
                                    .with_primary_label(bspan, "private item re-exported here")
                                    .with_secondary_label(def_span, "defined as private here"),
                                );
                            }
                            match target {
                                ResolvedTarget::Def(kind, target_id) => {
                                    let (from_file, is_namespace) = if kind == DefKind::FileMod {
                                        (Some(self.state.defs[target_id.0 as usize].file), true)
                                    } else {
                                        (None, false)
                                    };
                                    self.insert_use_binding(
                                        Reexport {
                                            owner,
                                            target_kind: kind,
                                            target_id,
                                            alias: binding.alias,
                                            visibility: item.visibility,
                                            from_file,
                                            is_namespace,
                                        },
                                        bspan,
                                    );
                                }
                                ResolvedTarget::StdMod(m) => {
                                    self.insert_std_mod(
                                        owner,
                                        binding.alias,
                                        m,
                                        item.visibility,
                                        bspan,
                                    );
                                }
                                ResolvedTarget::StdType(t) => {
                                    self.insert_std_type(
                                        owner,
                                        binding.alias,
                                        t,
                                        item.visibility,
                                        bspan,
                                    );
                                }
                                ResolvedTarget::StdFn(f) => {
                                    self.insert_std_fn(
                                        owner,
                                        binding.alias,
                                        f,
                                        item.visibility,
                                        bspan,
                                    );
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn lookup_scope_target(
        &self,
        scope: ScopeOwner,
        seg: Symbol,
    ) -> Option<(ResolvedTarget, Visibility, Span)> {
        if let Some(&ModMember {
            kind,
            def_id,
            visibility,
            span,
        }) = self.state.mod_members.get(&scope).and_then(|m| m.get(&seg))
        {
            return Some((ResolvedTarget::Def(kind, def_id), visibility, span));
        }
        if let Some(&b) = self.state.std_mods.get(&scope).and_then(|m| m.get(&seg)) {
            return Some((ResolvedTarget::StdMod(b.item), b.visibility, b.span));
        }
        if let Some(&b) = self.state.std_types.get(&scope).and_then(|m| m.get(&seg)) {
            return Some((ResolvedTarget::StdType(b.item), b.visibility, b.span));
        }
        if let Some(&b) = self.state.std_fns.get(&scope).and_then(|m| m.get(&seg)) {
            return Some((ResolvedTarget::StdFn(b.item), b.visibility, b.span));
        }
        None
    }

    fn step_target_segments(
        &mut self,
        mut cur: ResolvedTarget,
        mut cur_vis: Visibility,
        mut cur_span: Span,
        mut prev_name: Symbol,
        rest: &[Symbol],
        span: Span,
    ) -> Option<(ResolvedTarget, Visibility, Span)> {
        for (idx, &seg) in rest.iter().enumerate() {
            match cur {
                ResolvedTarget::Def(DefKind::Mod, id) => {
                    let target_owner = ScopeOwner::InlineMod(id);
                    let Some((next, vis, def_span)) = self.lookup_scope_target(target_owner, seg)
                    else {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0200,
                                format!(
                                    "`{}` not found in module `{}`",
                                    self.interner.resolve(seg),
                                    self.interner.resolve(self.state.defs[id.0 as usize].name)
                                ),
                            )
                            .with_primary_label(span, "unresolved member"),
                        );
                        return None;
                    };
                    let inside_target = self.scope_stack.contains(&target_owner);
                    if vis == Visibility::Private && !inside_target {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0203,
                                format!(
                                    "`{}` is private to module `{}`",
                                    self.interner.resolve(seg),
                                    self.interner.resolve(self.state.defs[id.0 as usize].name)
                                ),
                            )
                            .with_primary_label(span, "private item accessed here")
                            .with_secondary_label(def_span, "defined as private here"),
                        );
                    }
                    cur = next;
                    cur_vis = vis;
                    cur_span = def_span;
                    prev_name = seg;
                }
                ResolvedTarget::Def(DefKind::FileMod, id) => {
                    let target_owner = ScopeOwner::File(self.state.defs[id.0 as usize].file);
                    let Some((next, vis, def_span)) = self.lookup_scope_target(target_owner, seg)
                    else {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0200,
                                format!(
                                    "`{}` not found in imported module",
                                    self.interner.resolve(seg)
                                ),
                            )
                            .with_primary_label(span, "unresolved imported item"),
                        );
                        return None;
                    };
                    let inside_target = self.scope_stack.contains(&target_owner);
                    if vis == Visibility::Private && !inside_target {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0203,
                                format!(
                                    "`{}` is private in imported module",
                                    self.interner.resolve(seg)
                                ),
                            )
                            .with_primary_label(span, "private item imported here")
                            .with_secondary_label(def_span, "defined as private here"),
                        );
                    }
                    cur = next;
                    cur_vis = vis;
                    cur_span = def_span;
                    prev_name = seg;
                }
                ResolvedTarget::StdMod(std_mod) => {
                    let name = self.interner.resolve(seg);
                    if idx + 1 < rest.len() {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0200,
                                format!("`{name}` is not a module"),
                            )
                            .with_primary_label(span, "expected module"),
                        );
                        return None;
                    }
                    if let Some(ty) = StdBuiltinType::lookup(std_mod, name) {
                        return Some((ResolvedTarget::StdType(ty), Visibility::Public, cur_span));
                    }
                    if let Some(func) = StdBuiltinFn::lookup_in_std(std_mod, name) {
                        return Some((ResolvedTarget::StdFn(func), Visibility::Public, cur_span));
                    }
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0200,
                            format!(
                                "`{name}` not found in standard module `{}`",
                                self.interner.resolve(prev_name)
                            ),
                        )
                        .with_primary_label(span, "unresolved standard library item"),
                    );
                    return None;
                }
                _ => {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0200,
                            format!("`{}` is not a module", self.interner.resolve(prev_name)),
                        )
                        .with_primary_label(span, "expected module"),
                    );
                    return None;
                }
            }
        }
        Some((cur, cur_vis, cur_span))
    }

    fn resolve_use_target(
        &mut self,
        segments: &[Symbol],
        span: Span,
    ) -> Option<(ResolvedTarget, Visibility, Span)> {
        let &first = segments.first()?;
        let mut found = None;
        for &scope in self.scope_stack.iter().rev() {
            if let Some(entry) = self.lookup_scope_target(scope, first) {
                found = Some(entry);
                break;
            }
        }
        let Some((cur, vis, def_span)) = found else {
            let full: Vec<&str> = segments.iter().map(|s| self.interner.resolve(*s)).collect();
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0200,
                    format!("unresolved path `{}`", full.join("::")),
                )
                .with_primary_label(span, "not found in this scope"),
            );
            return None;
        };
        let (target, _, target_span) =
            self.step_target_segments(cur, vis, def_span, first, &segments[1..], span)?;
        let target_vis = match target {
            ResolvedTarget::Def(_, id) => self.state.defs[id.0 as usize].visibility,
            ResolvedTarget::StdMod(_) | ResolvedTarget::StdType(_) | ResolvedTarget::StdFn(_) => {
                Visibility::Public
            }
        };
        Some((target, target_vis, target_span))
    }

    fn resolve_in_external_file(
        &mut self,
        target_file: FileId,
        segments: &[Symbol],
        span: Span,
    ) -> Option<ResolvedTarget> {
        let root_def = *self.state.file_root_defs.get(&target_file)?;
        let root_name = self.state.defs[root_def.0 as usize].name;
        let root_span = self.state.defs[root_def.0 as usize].span;
        let (target, _, _) = self.step_target_segments(
            ResolvedTarget::Def(DefKind::FileMod, root_def),
            Visibility::Public,
            root_span,
            root_name,
            segments,
            span,
        )?;
        Some(target)
    }

    fn resolve_items(&mut self, items: &[ItemId]) {
        for &item_id in items {
            let item = &self.hir.items[item_id];
            match &item.kind {
                ItemKind::Mod(m) => {
                    if let Some(&mod_def) = self.item_defs.get(&item_id) {
                        self.scope_stack.push(ScopeOwner::InlineMod(mod_def));
                        self.resolve_items(&m.items);
                        self.scope_stack.pop();
                    }
                }
                ItemKind::TypeAlias(t) => {
                    let pushed = self
                        .item_defs
                        .get(&item_id)
                        .copied()
                        .is_some_and(|id| self.push_type_params(id));
                    self.resolve_type(t.ty);
                    if pushed {
                        self.type_param_scopes.pop();
                    }
                }
                ItemKind::OpaqueType(o) => {
                    let pushed = self
                        .item_defs
                        .get(&item_id)
                        .copied()
                        .is_some_and(|id| self.push_type_params(id));
                    self.resolve_type(o.underlying);
                    if pushed {
                        self.type_param_scopes.pop();
                    }
                }
                ItemKind::Const(c) => {
                    self.resolve_type(c.ty);
                    self.resolve_expr(c.value);
                }
                ItemKind::Fn(f) => {
                    let pushed = self
                        .item_defs
                        .get(&item_id)
                        .copied()
                        .is_some_and(|id| self.push_type_params(id));
                    for p in &f.sig.params {
                        self.resolve_type(p.ty);
                    }
                    self.resolve_type(f.sig.ret_ty);
                    for (eidx, eff) in f.sig.effects.iter().enumerate() {
                        if let Some(tp_id) = self.resolve_effect_item(eff) {
                            self.fn_effect_row_res.insert((item_id, eidx), tp_id);
                        }
                    }
                    self.local_scopes.push(fx_index_map());
                    let mut seen_params: FxIndexMap<Symbol, Span> = fx_index_map();
                    for (idx, p) in f.sig.params.iter().enumerate() {
                        let Some(name) = p.name else {
                            continue;
                        };
                        let pspan = Span::new(self.hir.file, p.range);
                        if let Some(&prev_span) = seen_params.get(&name) {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0202,
                                    format!(
                                        "duplicate parameter `{}` in function",
                                        self.interner.resolve(name)
                                    ),
                                )
                                .with_primary_label(pspan, "duplicate parameter")
                                .with_secondary_label(prev_span, "first declared here"),
                            );
                        } else {
                            seen_params.insert(name, pspan);
                        }
                        let local_id = self.alloc_local(name, false, pspan);
                        self.param_locals.insert((item_id, idx), local_id);
                    }
                    self.resolve_expr(f.body);
                    self.local_scopes.pop();
                    if pushed {
                        self.type_param_scopes.pop();
                    }
                }
                ItemKind::ExternBlock(eb) => {
                    for (fn_idx, efn) in eb.fns.iter().enumerate() {
                        let pushed = self
                            .extern_fn_defs
                            .get(&(item_id, fn_idx))
                            .copied()
                            .is_some_and(|id| self.push_type_params(id));
                        let mut seen_params: FxIndexMap<Symbol, Span> = fx_index_map();
                        for p in &efn.sig.params {
                            if let Some(name) = p.name {
                                let pspan = Span::new(self.hir.file, p.range);
                                if let Some(&prev_span) = seen_params.get(&name) {
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0202,
                                            format!(
                                                "duplicate parameter `{}` in extern function",
                                                self.interner.resolve(name)
                                            ),
                                        )
                                        .with_primary_label(pspan, "duplicate parameter")
                                        .with_secondary_label(prev_span, "first declared here"),
                                    );
                                } else {
                                    seen_params.insert(name, pspan);
                                }
                            }
                            self.resolve_type(p.ty);
                        }
                        self.resolve_type(efn.sig.ret_ty);
                        for (eidx, eff) in efn.sig.effects.iter().enumerate() {
                            if let Some(tp_id) = self.resolve_effect_item(eff) {
                                self.extern_fn_effect_row_res
                                    .insert((item_id, fn_idx, eidx), tp_id);
                            }
                        }
                        if pushed {
                            self.type_param_scopes.pop();
                        }
                    }
                }
                ItemKind::Use(_) | ItemKind::ExternType(_) => {}
            }
        }
    }

    fn resolve_effect_item(&mut self, eff: &EffectItem) -> Option<TypeParamId> {
        match eff {
            EffectItem::Ask(ty) | EffectItem::Throw(ty) => {
                self.resolve_type(*ty);
                None
            }
            EffectItem::RowVar(row_use) => self.resolve_row_var(*row_use),
        }
    }

    fn resolve_row_var(&mut self, row_use: RowUseId) -> Option<TypeParamId> {
        let ru = self.hir.row_uses[row_use];
        let sym = ru.name;
        let span = Span::new(self.hir.file, ru.range);
        if let Some(tp_id) = self.lookup_type_param(sym) {
            let info = &self.state.type_params[tp_id.0 as usize];
            if info.kind == TypeParamKind::Row {
                return Some(tp_id);
            }
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0300,
                    format!(
                        "`{}` is a type parameter, not a row parameter (`..{}`)",
                        self.interner.resolve(sym),
                        self.interner.resolve(sym)
                    ),
                )
                .with_primary_label(span, "expected row parameter"),
            );
            return None;
        }
        self.state.diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0200,
                format!(
                    "unresolved row parameter `..{}`",
                    self.interner.resolve(sym)
                ),
            )
            .with_primary_label(span, "not declared in generic parameters"),
        );
        None
    }

    fn resolve_type(&mut self, ty_id: TypeExprId) {
        let span = self.hir.source_map.type_span(ty_id);
        match &self.hir.types[ty_id] {
            TypeExpr::Path { segments, args } => {
                let res = self.resolve_type_path(segments, span);
                self.type_res.insert(ty_id, res);
                for (idx, arg) in args.iter().enumerate() {
                    match arg {
                        TypeArg::Type(t) => self.resolve_type(*t),
                        TypeArg::RowVar(row_use) => {
                            if let Some(tp_id) = self.resolve_row_var(*row_use) {
                                self.type_arg_row_res.insert((ty_id, idx), tp_id);
                            }
                        }
                    }
                }
            }
            TypeExpr::Tuple(elems) => {
                for &e in elems {
                    self.resolve_type(e);
                }
            }
            TypeExpr::Record { fields, tail } => {
                for &(_, fty) in fields {
                    self.resolve_type(fty);
                }
                if let Some(row_use) = tail
                    && let Some(tp_id) = self.resolve_row_var(*row_use)
                {
                    self.row_tail_res.insert(ty_id, tp_id);
                }
            }
            TypeExpr::Variant { cases, tail } => {
                for &(_, payload) in cases {
                    if let Some(p) = payload {
                        self.resolve_type(p);
                    }
                }
                if let Some(row_use) = tail
                    && let Some(tp_id) = self.resolve_row_var(*row_use)
                {
                    self.row_tail_res.insert(ty_id, tp_id);
                }
            }
            TypeExpr::Fn {
                params,
                ret,
                effects,
                ..
            } => {
                for &p in params {
                    self.resolve_type(p);
                }
                self.resolve_type(*ret);
                for (eidx, eff) in effects.iter().enumerate() {
                    if let Some(tp_id) = self.resolve_effect_item(eff) {
                        self.type_effect_row_res.insert((ty_id, eidx), tp_id);
                    }
                }
            }
            TypeExpr::Unit | TypeExpr::Error => {}
        }
    }

    fn resolve_type_path(&mut self, segments: &[Symbol], span: Span) -> Res {
        if segments.len() == 1 {
            if let Some(tp_id) = self.lookup_type_param(segments[0]) {
                let info = &self.state.type_params[tp_id.0 as usize];
                if info.kind == TypeParamKind::Row {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0300,
                            format!(
                                "row parameter `{}` must be written with `..` inside a record or variant row",
                                self.interner.resolve(segments[0])
                            ),
                        )
                        .with_primary_label(span, "row parameter used as plain type"),
                    );
                    return Res::Error;
                }
                return Res::TypeParam(tp_id);
            }
            let name = self.interner.resolve(segments[0]);
            if let Some(prim) = lookup_prim_ty(name) {
                return Res::Prim(prim);
            }
            // Compile-time type locals (e.g. `let Inner = Type::inner(T)`) shadow outer module types.
            if let Some(lid) = self.lookup_local(segments[0])
                && self.comptime_type_locals.contains(&lid)
            {
                return Res::Local(lid);
            }
            // Check innermost enclosing lexical module binding (stopping at the first scope that
            // defines `segments[0]` so an inner `fn Foo` properly shadows an outer `type Foo`!).
            let mut found_in_mod = false;
            for &owner in self.scope_stack.iter().rev() {
                if let Some((target, _, _)) = self.lookup_scope_target(owner, segments[0]) {
                    found_in_mod = true;
                    match target {
                        ResolvedTarget::StdType(st) => return Res::StdType(st),
                        ResolvedTarget::Def(kind, def_id)
                            if matches!(
                                kind,
                                DefKind::TypeAlias | DefKind::OpaqueType | DefKind::ExternType
                            ) =>
                        {
                            return Res::Def(kind, def_id);
                        }
                        _ => break,
                    }
                }
            }
            // Only fall back to non-comptime runtime locals when no module binding exists (so
            // `fn make(User: Int) -> User { let u: User = ... }` resolves `User` to `type User`,
            // while `let x = 1; let y: x = 1;` still hits the clear type-checker diagnostic).
            if !found_in_mod && let Some(lid) = self.lookup_local(segments[0]) {
                return Res::Local(lid);
            }
        }
        let res = self.resolve_path(segments, span, true);
        if let Res::Def(kind, _) = res
            && !matches!(
                kind,
                DefKind::TypeAlias | DefKind::OpaqueType | DefKind::ExternType
            )
        {
            let full: Vec<&str> = segments.iter().map(|s| self.interner.resolve(*s)).collect();
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0200,
                    format!("expected a type, found {kind:?} `{}`", full.join("::")),
                )
                .with_primary_label(span, "not a type"),
            );
            return Res::Error;
        }
        if let Res::StdFn(_) = res {
            let full: Vec<&str> = segments.iter().map(|s| self.interner.resolve(*s)).collect();
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0200,
                    format!("expected a type, found function `{}`", full.join("::")),
                )
                .with_primary_label(span, "not a type"),
            );
            return Res::Error;
        }
        res
    }

    fn resolve_expr(&mut self, expr_id: ExprId) {
        let span = self.hir.source_map.expr_span(expr_id);
        match &self.hir.exprs[expr_id] {
            Expr::Literal(_) | Expr::PerformAsk | Expr::Missing => {}
            Expr::Path(segments) => {
                let res = self.resolve_value_path(segments, span);
                self.expr_res.insert(expr_id, res);
            }
            Expr::Variant { payload, .. } => {
                if let Some(p) = payload {
                    self.resolve_expr(*p);
                }
            }
            Expr::Record { spread, fields } => {
                if let Some(s) = spread {
                    self.resolve_expr(*s);
                }
                for &(_, val) in fields {
                    self.resolve_expr(val);
                }
            }
            Expr::Array(elems) | Expr::Tuple(elems) => {
                for &e in elems {
                    self.resolve_expr(e);
                }
            }
            Expr::Unary { expr, .. } => self.resolve_expr(*expr),
            Expr::Binary { lhs, rhs, .. } => {
                self.resolve_expr(*lhs);
                self.resolve_expr(*rhs);
            }
            Expr::Field { base, .. } => self.resolve_expr(*base),
            Expr::Call {
                callee,
                type_args,
                args,
            } => {
                self.resolve_expr(*callee);
                for (idx, ta) in type_args.iter().enumerate() {
                    match ta {
                        TypeArg::Type(t) => self.resolve_type(*t),
                        TypeArg::RowVar(row_use) => {
                            if let Some(tp_id) = self.resolve_row_var(*row_use) {
                                self.call_type_arg_row_res.insert((expr_id, idx), tp_id);
                            }
                        }
                    }
                }
                for &a in args {
                    self.resolve_expr(a);
                }
            }
            Expr::Block { stmts, tail } => {
                self.local_scopes.push(fx_index_map());
                for &stmt_id in stmts {
                    self.resolve_stmt(stmt_id);
                }
                if let Some(t) = tail {
                    self.resolve_expr(*t);
                }
                self.local_scopes.pop();
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                self.resolve_expr(*cond);
                self.resolve_expr(*then_branch);
                if let Some(e) = else_branch {
                    self.resolve_expr(*e);
                }
            }
            Expr::Match { scrutinee, arms } => {
                self.resolve_expr(*scrutinee);
                let scrut_is_type = self.expr_may_be_comptime_type(*scrutinee);
                let scrut_is_meta = self.expr_is_comptime_meta_local(*scrutinee);
                for arm in arms {
                    self.local_scopes.push(fx_index_map());
                    self.bind_pat(arm.pat, false);
                    if scrut_is_type {
                        self.mark_pat_ident_as_comptime_type(arm.pat);
                    } else if scrut_is_meta {
                        self.mark_comptime_meta_pat(arm.pat);
                    }
                    if let Some(g) = arm.guard {
                        self.resolve_expr(g);
                    }
                    self.resolve_expr(arm.body);
                    self.local_scopes.pop();
                }
            }
            Expr::Try {
                body,
                catch_binder,
                arms,
            } => {
                self.resolve_expr(*body);
                self.local_scopes.push(fx_index_map());
                if let Some(binder) = catch_binder {
                    let lid =
                        self.alloc_local(binder.sym, false, Span::new(self.hir.file, binder.range));
                    self.try_catch_locals.insert(expr_id, lid);
                }
                for arm in arms {
                    self.local_scopes.push(fx_index_map());
                    self.bind_pat(arm.pat, false);
                    if let Some(g) = arm.guard {
                        self.resolve_expr(g);
                    }
                    self.resolve_expr(arm.body);
                    self.local_scopes.pop();
                }
                self.local_scopes.pop();
            }
            Expr::Provide { env, body } => {
                self.resolve_expr(*env);
                self.resolve_expr(*body);
            }
            Expr::Throw(expr) => self.resolve_expr(*expr),
            Expr::Closure {
                params,
                ret_ty,
                effects,
                body,
                ..
            } => {
                if let Some(r) = ret_ty {
                    self.resolve_type(*r);
                }
                for (eidx, eff) in effects.iter().enumerate() {
                    if let Some(tp_id) = self.resolve_effect_item(eff) {
                        self.closure_effect_row_res.insert((expr_id, eidx), tp_id);
                    }
                }
                self.local_scopes.push(fx_index_map());
                let mut seen_params: FxIndexMap<Symbol, Span> = fx_index_map();
                for (idx, p) in params.iter().enumerate() {
                    if let Some(ty) = p.ty {
                        self.resolve_type(ty);
                    }
                    let Some(name) = p.name else {
                        continue;
                    };
                    let pspan = Span::new(self.hir.file, p.range);
                    if let Some(&prev_span) = seen_params.get(&name) {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0202,
                                format!(
                                    "duplicate parameter `{}` in closure",
                                    self.interner.resolve(name)
                                ),
                            )
                            .with_primary_label(pspan, "duplicate parameter")
                            .with_secondary_label(prev_span, "first declared here"),
                        );
                    } else {
                        seen_params.insert(name, pspan);
                    }
                    let lid = self.alloc_local(name, false, pspan);
                    self.closure_param_locals.insert((expr_id, idx), lid);
                }
                self.resolve_expr(*body);
                self.local_scopes.pop();
            }
        }
    }

    fn resolve_stmt(&mut self, stmt_id: StmtId) {
        match &self.hir.stmts[stmt_id] {
            Stmt::Let {
                is_mut,
                pat,
                ty,
                value,
            } => {
                if let Some(t) = ty {
                    self.resolve_type(*t);
                }
                self.resolve_expr(*value);
                self.bind_pat(*pat, *is_mut);
                if !*is_mut && ty.is_none() {
                    if self.expr_may_be_comptime_type(*value) {
                        self.mark_pat_ident_as_comptime_type(*pat);
                    } else if self.expr_is_comptime_meta_local(*value) {
                        self.mark_comptime_meta_pat(*pat);
                    }
                }
            }
            Stmt::Const(c) => {
                self.resolve_type(c.ty);
                self.resolve_expr(c.value);
                if let Some(name) = c.name {
                    let span = self.hir.source_map.stmt_span(stmt_id);
                    let lid = self.alloc_local(name, false, span);
                    self.stmt_locals.insert(stmt_id, lid);
                }
            }
            Stmt::Assign {
                target,
                target_range,
                value,
            } => {
                self.resolve_expr(*value);
                let span = Span::new(self.hir.file, *target_range);
                if let Some(lid) = self.lookup_local(*target) {
                    if !self.locals[lid.0 as usize].is_mut {
                        let def_span = self.locals[lid.0 as usize].span;
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0206,
                                format!(
                                    "cannot assign to immutable local variable `{}`",
                                    self.interner.resolve(*target)
                                ),
                            )
                            .with_primary_label(span, "cannot assign here")
                            .with_secondary_label(def_span, "consider declaring with `let mut`"),
                        );
                    }
                    self.assign_targets.insert(stmt_id, lid);
                } else {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0206,
                            format!(
                                "cannot assign to `{}`: target must be a mutable local variable",
                                self.interner.resolve(*target)
                            ),
                        )
                        .with_primary_label(span, "not a mutable local variable"),
                    );
                }
            }
            Stmt::For {
                is_comptime,
                pat,
                iter,
                body,
            } => {
                self.resolve_expr(*iter);
                let is_meta_iter = *is_comptime && self.expr_is_type_reflection_iter(*iter);
                self.local_scopes.push(fx_index_map());
                self.bind_pat(*pat, false);
                if is_meta_iter {
                    self.mark_comptime_meta_pat(*pat);
                }
                self.resolve_expr(*body);
                self.local_scopes.pop();
            }
            Stmt::While { cond, body } => {
                self.resolve_expr(*cond);
                self.resolve_expr(*body);
            }
            Stmt::Return(expr) => {
                if let Some(e) = expr {
                    self.resolve_expr(*e);
                }
            }
            Stmt::Throw(expr) | Stmt::Expr(expr) => self.resolve_expr(*expr),
            Stmt::Break | Stmt::Continue => {}
        }
    }

    fn bind_pat(&mut self, pat_id: PatId, is_mut: bool) {
        let mut seen = fx_index_set();
        self.bind_pat_with_reuse(pat_id, is_mut, None, &mut seen);
    }

    fn bind_pat_with_reuse(
        &mut self,
        pat_id: PatId,
        is_mut: bool,
        reuse: Option<&FxIndexMap<Symbol, LocalId>>,
        seen_in_pat: &mut FxIndexSet<Symbol>,
    ) {
        match &self.hir.pats[pat_id] {
            Pat::Ident(sym) => {
                let span = self.hir.source_map.pat_span(pat_id);
                if !seen_in_pat.insert(*sym) {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0202,
                            format!(
                                "identifier `{}` bound more than once in same pattern",
                                self.interner.resolve(*sym)
                            ),
                        )
                        .with_primary_label(span, "duplicate pattern binding"),
                    );
                }
                let lid = if let Some(map) = reuse
                    && let Some(&existing) = map.get(sym)
                {
                    existing
                } else {
                    self.alloc_local(*sym, is_mut, span)
                };
                self.pat_locals.insert(pat_id, lid);
            }
            Pat::Variant { payload, .. } => {
                if let Some(p) = payload {
                    self.bind_pat_with_reuse(*p, is_mut, reuse, seen_in_pat);
                }
            }
            Pat::Tuple(elems) => {
                for &e in elems {
                    self.bind_pat_with_reuse(e, is_mut, reuse, seen_in_pat);
                }
            }
            Pat::Record { fields, .. } => {
                for &(_, sub) in fields {
                    self.bind_pat_with_reuse(sub, is_mut, reuse, seen_in_pat);
                }
            }
            Pat::Or(alts) => {
                if alts.is_empty() {
                    return;
                }
                let mut first_seen = seen_in_pat.clone();
                let mut first_bindings: FxIndexMap<Symbol, LocalId> = fx_index_map();
                self.bind_pat_with_reuse(alts[0], is_mut, reuse, &mut first_seen);
                self.collect_bound_locals(alts[0], &mut first_bindings);

                for &alt in &alts[1..] {
                    let mut alt_seen = seen_in_pat.clone();
                    self.bind_pat_with_reuse(alt, is_mut, Some(&first_bindings), &mut alt_seen);
                    let mut alt_bindings: FxIndexMap<Symbol, LocalId> = fx_index_map();
                    self.collect_bound_locals(alt, &mut alt_bindings);
                    if alt_bindings.len() != first_bindings.len()
                        || !alt_bindings.keys().all(|k| first_bindings.contains_key(k))
                    {
                        let span = self.hir.source_map.pat_span(alt);
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0200,
                                "all alternatives in an OR pattern must bind the same set of variables",
                            )
                            .with_primary_label(span, "inconsistent bindings across `|` pattern"),
                        );
                    }
                }
                *seen_in_pat = first_seen;
            }
            Pat::Wildcard | Pat::Literal(_) | Pat::Error => {}
        }
    }

    fn collect_bound_locals(&self, pat_id: PatId, out: &mut FxIndexMap<Symbol, LocalId>) {
        match &self.hir.pats[pat_id] {
            Pat::Ident(sym) => {
                if let Some(&lid) = self.pat_locals.get(&pat_id) {
                    out.insert(*sym, lid);
                }
            }
            Pat::Variant { payload, .. } => {
                if let Some(p) = payload {
                    self.collect_bound_locals(*p, out);
                }
            }
            Pat::Tuple(elems) => {
                for &e in elems {
                    self.collect_bound_locals(e, out);
                }
            }
            Pat::Record { fields, .. } => {
                for &(_, sub) in fields {
                    self.collect_bound_locals(sub, out);
                }
            }
            Pat::Or(alts) => {
                if let Some(&first) = alts.first() {
                    self.collect_bound_locals(first, out);
                }
            }
            Pat::Wildcard | Pat::Literal(_) | Pat::Error => {}
        }
    }

    fn lookup_local(&self, sym: Symbol) -> Option<LocalId> {
        for scope in self.local_scopes.iter().rev() {
            if let Some(&lid) = scope.get(&sym) {
                return Some(lid);
            }
        }
        None
    }

    fn unwrap_transparent_block(&self, mut expr_id: ExprId) -> ExprId {
        while let Expr::Block {
            stmts,
            tail: Some(t),
        } = &self.hir.exprs[expr_id]
        {
            if stmts.is_empty() {
                expr_id = *t;
            } else {
                break;
            }
        }
        expr_id
    }

    fn expr_is_type_reflection_iter(&self, expr_id: ExprId) -> bool {
        let inner = self.unwrap_transparent_block(expr_id);
        matches!(
            &self.hir.exprs[inner],
            Expr::Call { callee, .. }
                if matches!(
                    self.expr_res.get(callee),
                    Some(Res::StdFn(StdBuiltinFn::TypeFields | StdBuiltinFn::TypeVariants))
                )
        )
    }

    fn expr_is_comptime_meta_local(&self, expr_id: ExprId) -> bool {
        let inner = self.unwrap_transparent_block(expr_id);
        matches!(
            &self.hir.exprs[inner],
            Expr::Path(_)
                if matches!(
                    self.expr_res.get(&inner),
                    Some(Res::Local(lid)) if self.comptime_meta_locals.contains(lid)
                )
        )
    }

    fn expr_may_be_comptime_type(&self, expr_id: ExprId) -> bool {
        match &self.hir.exprs[expr_id] {
            Expr::Path(_) => match self.expr_res.get(&expr_id) {
                Some(Res::TypeParam(tp_id)) => {
                    self.state.type_params[tp_id.0 as usize].kind == TypeParamKind::ComptimeType
                }
                Some(Res::Local(lid)) => self.comptime_type_locals.contains(lid),
                _ => false,
            },
            Expr::Field { base, field } => {
                matches!(self.interner.resolve(*field), "ty" | "payloadTy")
                    && self.expr_is_comptime_meta_local(*base)
            }
            Expr::Call { callee, .. } => {
                matches!(
                    self.expr_res.get(callee),
                    Some(Res::StdFn(StdBuiltinFn::TypeInner))
                )
            }
            Expr::Block { tail: Some(t), .. } => self.expr_may_be_comptime_type(*t),
            Expr::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.expr_may_be_comptime_type(*then_branch)
                    || else_branch.is_some_and(|e| self.expr_may_be_comptime_type(e))
            }
            Expr::Match { arms, .. } => arms
                .iter()
                .any(|arm| self.expr_may_be_comptime_type(arm.body)),
            _ => false,
        }
    }

    fn mark_pat_ident_as_comptime_type(&mut self, pat_id: PatId) {
        match &self.hir.pats[pat_id] {
            Pat::Ident(_) => {
                if let Some(&lid) = self.pat_locals.get(&pat_id) {
                    self.comptime_type_locals.insert(lid);
                }
            }
            Pat::Or(alts) => {
                for &alt in alts {
                    self.mark_pat_ident_as_comptime_type(alt);
                }
            }
            _ => {}
        }
    }

    fn mark_comptime_meta_pat(&mut self, pat_id: PatId) {
        match &self.hir.pats[pat_id] {
            Pat::Ident(_) => {
                if let Some(&lid) = self.pat_locals.get(&pat_id) {
                    self.comptime_meta_locals.insert(lid);
                }
            }
            Pat::Record { fields, .. } => {
                for &(fname, sub) in fields {
                    if matches!(self.interner.resolve(fname), "ty" | "payloadTy") {
                        self.mark_pat_ident_as_comptime_type(sub);
                    }
                }
            }
            Pat::Or(alts) => {
                for &alt in alts {
                    self.mark_comptime_meta_pat(alt);
                }
            }
            _ => {}
        }
    }

    fn resolve_value_path(&mut self, segments: &[Symbol], span: Span) -> Res {
        if segments.len() == 1
            && let Some(lid) = self.lookup_local(segments[0])
        {
            return Res::Local(lid);
        }
        // `comptime T: type` parameters are first-class type values in `Type::*(T)` expressions
        if segments.len() == 1
            && let Some(tp_id) = self.lookup_type_param(segments[0])
            && self.state.type_params[tp_id.0 as usize].kind == TypeParamKind::ComptimeType
        {
            return Res::TypeParam(tp_id);
        }
        // Check lexical module chain first so local modules/imports can shadow prelude names
        let shadowed_in_lexical = segments.first().is_some_and(|first| {
            self.scope_stack
                .iter()
                .rev()
                .any(|&owner| self.lookup_scope_target(owner, *first).is_some())
        });
        if !shadowed_in_lexical && segments.len() == 2 {
            let m = self.interner.resolve(segments[0]);
            let f = self.interner.resolve(segments[1]);
            if let Some(builtin) = StdBuiltinFn::lookup(m, f) {
                return Res::StdFn(builtin);
            }
        }
        let res = self.resolve_path(segments, span, false);
        if let Res::Def(kind, _) = res
            && !matches!(kind, DefKind::Fn | DefKind::ExternFn | DefKind::Const)
        {
            let full: Vec<&str> = segments.iter().map(|s| self.interner.resolve(*s)).collect();
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0200,
                    format!("expected a value, found {kind:?} `{}`", full.join("::")),
                )
                .with_primary_label(span, "not a value"),
            );
            return Res::Error;
        }
        if let Res::StdType(_) = res {
            let full: Vec<&str> = segments.iter().map(|s| self.interner.resolve(*s)).collect();
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0200,
                    format!("expected a value, found type `{}`", full.join("::")),
                )
                .with_primary_label(span, "not a value"),
            );
            return Res::Error;
        }
        res
    }

    /// Resolve a possibly qualified path using lexical inline `mod` scoping, `pub` checks,
    /// and re-exported `std:*` modules/types/functions.
    fn resolve_path(&mut self, segments: &[Symbol], span: Span, prefer_type: bool) -> Res {
        let Some(&first) = segments.first() else {
            return Res::Error;
        };

        // Search enclosing lexical module chain from innermost to file root
        let mut found: Option<(ResolvedTarget, Visibility, Span)> = None;
        for &owner in self.scope_stack.iter().rev() {
            if let Some(entry) = self.lookup_scope_target(owner, first) {
                found = Some(entry);
                break;
            }
        }

        let Some((cur, vis, def_span)) = found else {
            let full: Vec<&str> = segments.iter().map(|s| self.interner.resolve(*s)).collect();
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0200,
                    format!("unresolved path `{}`", full.join("::")),
                )
                .with_primary_label(span, "not found in this scope"),
            );
            return Res::Error;
        };

        let Some((target, _, _)) =
            self.step_target_segments(cur, vis, def_span, first, &segments[1..], span)
        else {
            return Res::Error;
        };

        match target {
            ResolvedTarget::Def(kind, id) => Res::Def(kind, id),
            ResolvedTarget::StdType(ty) => Res::StdType(ty),
            ResolvedTarget::StdFn(f) => Res::StdFn(f),
            ResolvedTarget::StdMod(_) => {
                let full: Vec<&str> = segments.iter().map(|s| self.interner.resolve(*s)).collect();
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0200,
                        format!(
                            "expected a {}, found standard module `{}`",
                            if prefer_type { "type" } else { "value" },
                            full.join("::")
                        ),
                    )
                    .with_primary_label(
                        span,
                        if prefer_type {
                            "not a type"
                        } else {
                            "not a value"
                        },
                    ),
                );
                Res::Error
            }
        }
    }
}

/// Compute all [`DefId`]s publicly reachable from each file's root exports (including `pub use`).
fn compute_public_defs(
    order: &[FileId],
    mod_members: &ModMembersMap,
    defs: &[DefInfo],
) -> FxIndexSet<DefId> {
    let mut public_defs = fx_index_set();
    let mut worklist: Vec<ScopeOwner> = order.iter().map(|&f| ScopeOwner::File(f)).collect();
    let mut visited_scopes: FxIndexSet<ScopeOwner> = fx_index_set();

    while let Some(scope) = worklist.pop() {
        if !visited_scopes.insert(scope) {
            continue;
        }
        let Some(members) = mod_members.get(&scope) else {
            continue;
        };
        for member in members.values() {
            if member.visibility != Visibility::Public {
                continue;
            }
            // Only treat a definition as genuinely public if the definition itself is `pub`
            if defs[member.def_id.0 as usize].visibility != Visibility::Public {
                continue;
            }
            public_defs.insert(member.def_id);
            match member.kind {
                DefKind::Mod => worklist.push(ScopeOwner::InlineMod(member.def_id)),
                DefKind::FileMod => {
                    worklist.push(ScopeOwner::File(defs[member.def_id.0 as usize].file));
                }
                _ => {}
            }
        }
    }

    public_defs
}

/// Enforce Private-in-Public (`E0208`): a publicly reachable `fn`, `const`, or `type` signature
/// must not expose a non-publicly-reachable type definition.
fn check_private_in_public(
    hirs: &FxIndexMap<FileId, &ModuleHir>,
    order: &[FileId],
    state: &ProjectState,
    public_defs: &FxIndexSet<DefId>,
    interner: &Interner,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for &file_id in order {
        let Some(&hir) = hirs.get(&file_id) else {
            continue;
        };
        let Some(rf) = state.files.get(&file_id) else {
            continue;
        };
        check_items_pip(
            hir,
            rf,
            &hir.root_items,
            state,
            public_defs,
            interner,
            diagnostics,
        );
    }
}

fn check_items_pip(
    hir: &ModuleHir,
    rf: &ResolvedFile,
    items: &[ItemId],
    state: &ProjectState,
    public_defs: &FxIndexSet<DefId>,
    interner: &Interner,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for &item_id in items {
        let item = &hir.items[item_id];
        match &item.kind {
            ItemKind::Mod(m) => {
                // Still recurse because a private mod may contain `pub` items re-exported via `pub use`
                check_items_pip(hir, rf, &m.items, state, public_defs, interner, diagnostics);
            }
            ItemKind::ExternBlock(eb) => {
                for (idx, ef) in eb.fns.iter().enumerate() {
                    if let Some(&ef_def) = rf.extern_fn_defs.get(&(item_id, idx))
                        && public_defs.contains(&ef_def)
                    {
                        for p in &ef.sig.params {
                            check_type_pip(
                                hir,
                                rf,
                                p.ty,
                                state,
                                public_defs,
                                interner,
                                diagnostics,
                            );
                        }
                        check_type_pip(
                            hir,
                            rf,
                            ef.sig.ret_ty,
                            state,
                            public_defs,
                            interner,
                            diagnostics,
                        );
                        for eff in &ef.sig.effects {
                            match eff {
                                EffectItem::Ask(t) | EffectItem::Throw(t) => {
                                    check_type_pip(
                                        hir,
                                        rf,
                                        *t,
                                        state,
                                        public_defs,
                                        interner,
                                        diagnostics,
                                    );
                                }
                                EffectItem::RowVar(_) => {}
                            }
                        }
                    }
                }
            }
            ItemKind::Fn(f) => {
                let Some(&def_id) = rf.item_defs.get(&item_id) else {
                    continue;
                };
                if !public_defs.contains(&def_id) {
                    continue;
                }
                for p in &f.sig.params {
                    check_type_pip(hir, rf, p.ty, state, public_defs, interner, diagnostics);
                }
                check_type_pip(
                    hir,
                    rf,
                    f.sig.ret_ty,
                    state,
                    public_defs,
                    interner,
                    diagnostics,
                );
                for eff in &f.sig.effects {
                    match eff {
                        EffectItem::Ask(t) | EffectItem::Throw(t) => {
                            check_type_pip(hir, rf, *t, state, public_defs, interner, diagnostics);
                        }
                        EffectItem::RowVar(_) => {}
                    }
                }
            }
            ItemKind::Const(c) => {
                let Some(&def_id) = rf.item_defs.get(&item_id) else {
                    continue;
                };
                if !public_defs.contains(&def_id) {
                    continue;
                }
                check_type_pip(hir, rf, c.ty, state, public_defs, interner, diagnostics);
            }
            ItemKind::TypeAlias(t) => {
                let Some(&def_id) = rf.item_defs.get(&item_id) else {
                    continue;
                };
                if !public_defs.contains(&def_id) {
                    continue;
                }
                check_type_pip(hir, rf, t.ty, state, public_defs, interner, diagnostics);
            }
            // `OpaqueType`'s underlying representation is intentionally private!
            _ => {}
        }
    }
}

fn check_type_pip(
    hir: &ModuleHir,
    rf: &ResolvedFile,
    ty_id: TypeExprId,
    state: &ProjectState,
    public_defs: &FxIndexSet<DefId>,
    interner: &Interner,
    diagnostics: &mut Vec<Diagnostic>,
) {
    match &hir.types[ty_id] {
        TypeExpr::Path { args, .. } => {
            if let Some(&Res::Def(kind, target_def)) = rf.type_res.get(&ty_id)
                && matches!(
                    kind,
                    DefKind::TypeAlias | DefKind::OpaqueType | DefKind::ExternType
                )
                && !public_defs.contains(&target_def)
            {
                let span = hir.source_map.type_span(ty_id);
                let def_info = &state.defs[target_def.0 as usize];
                diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0208,
                        format!(
                            "private type `{}` cannot be exposed in public API",
                            interner.resolve(def_info.name)
                        ),
                    )
                    .with_primary_label(span, "private type exposed here")
                    .with_secondary_label(def_info.span, "type is private here"),
                );
            }
            for arg in args {
                if let TypeArg::Type(t) = arg {
                    check_type_pip(hir, rf, *t, state, public_defs, interner, diagnostics);
                }
            }
        }
        TypeExpr::Tuple(elems) => {
            for &e in elems {
                check_type_pip(hir, rf, e, state, public_defs, interner, diagnostics);
            }
        }
        TypeExpr::Record { fields, .. } => {
            for &(_, fty) in fields {
                check_type_pip(hir, rf, fty, state, public_defs, interner, diagnostics);
            }
        }
        TypeExpr::Variant { cases, .. } => {
            for &(_, payload) in cases {
                if let Some(p) = payload {
                    check_type_pip(hir, rf, p, state, public_defs, interner, diagnostics);
                }
            }
        }
        TypeExpr::Fn {
            params,
            ret,
            effects,
            ..
        } => {
            for &p in params {
                check_type_pip(hir, rf, p, state, public_defs, interner, diagnostics);
            }
            check_type_pip(hir, rf, *ret, state, public_defs, interner, diagnostics);
            for eff in effects {
                match eff {
                    EffectItem::Ask(t) | EffectItem::Throw(t) => {
                        check_type_pip(hir, rf, *t, state, public_defs, interner, diagnostics);
                    }
                    EffectItem::RowVar(_) => {}
                }
            }
        }
        TypeExpr::Unit | TypeExpr::Error => {}
    }
}

fn lookup_prim_ty(name: &str) -> Option<PrimTy> {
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

#[cfg(test)]
mod tests {
    use yuzu_base::FileId;
    use yuzu_syntax::parse;

    use super::*;

    #[test]
    fn lexical_inline_mod_sees_outer_and_blocks_private_access() {
        let mut interner = Interner::new();
        let src = r#"
const BASE: Int = 10;

pub mod Inner {
  fn secret() -> Int { BASE }
  pub fn exposed() -> Int { secret() }
}

pub fn ok() -> Int { Inner::exposed() }
pub fn bad() -> Int { Inner::secret() }
"#;
        let parsed = parse(FileId::new(0), src);
        let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
        let resolved = resolve_module(&lowered.hir, &mut interner);

        assert_eq!(resolved.diagnostics.len(), 1, "{:?}", resolved.diagnostics);
        assert_eq!(resolved.diagnostics[0].code, ErrorCode::E0203);
    }

    #[test]
    fn rejects_assignment_to_immutable_local() {
        let mut interner = Interner::new();
        let src = "fn f() -> Int { let x = 1; x = 2; x }";
        let parsed = parse(FileId::new(0), src);
        let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
        let resolved = resolve_module(&lowered.hir, &mut interner);
        assert_eq!(resolved.diagnostics.len(), 1);
        assert_eq!(resolved.diagnostics[0].code, ErrorCode::E0206);
    }

    #[test]
    fn enforces_private_in_public_and_allows_reexported_opaque() {
        let mut interner = Interner::new();
        let src = r#"
type Secret = Int;

mod internalId {
  pub opaque type RawId = String;
}

pub use internalId::{RawId as UserId};

pub fn ok(id: UserId) -> UserId { id }
pub fn leak(s: Secret) -> Secret { s }
"#;
        let parsed = parse(FileId::new(0), src);
        let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
        let resolved = resolve_module(&lowered.hir, &mut interner);
        assert!(
            resolved
                .diagnostics
                .iter()
                .all(|d| d.code == ErrorCode::E0208)
                && !resolved.diagnostics.is_empty(),
            "{:?}",
            resolved.diagnostics
        );
    }
}
