//! Name resolution, multi-file import DAG, lexical inline `mod` scoping, type parameters,
//! visibility, and Private-in-Public (`E0208`) enforcement.
//!
//! # Preconditions
//! - Depends only on `yuzu_base`, `yuzu_diagnostics`, `yuzu_hir`, and `yuzu_std`.
//!
//! # Postconditions
//! - Every path expression, path type, row variable occurrence, pattern identifier, and assignment
//!   target is mapped to a concrete [`Res`], [`LocalId`], or [`TypeParamId`] (or `Res::Error`).
//! - Cross-file imports obey strict DAG ordering (dependencies before dependents), `pub`
//!   visibility, and Private-in-Public (`E0208`) rules.

#![forbid(unsafe_code)]

mod collect;
pub mod def;
pub mod graph;
mod resolve;
mod scope;
mod visibility;

use yuzu_base::{FileId, FxIndexMap, Interner, Span, Symbol, fx_index_map, ice};
use yuzu_diagnostics::Diagnostic;
use yuzu_hir::{ExprId, ItemId, ModuleHir, PatId, RowUseId, StmtId, TypeExprId, Visibility};
pub use yuzu_std::{StdBuiltinFn, StdBuiltinType, StdModule, StdRuntimeFile};

pub use def::{
    DefId, DefInfo, DefKind, DefName, LocalId, LocalInfo, ModMember, ModMembersMap, PrimTy,
    Reexport, Res, ResolvedFile, ResolvedProject, ScopeOwner, TypeParamId, TypeParamInfo,
};
pub use graph::{
    ImportEdge, SpecifierKind, classify_specifier, is_known_std_module, is_valid_extern_specifier,
    topo_sort_files,
};

use scope::ScopeTable;
use visibility::{check_private_in_public, compute_public_defs};

/// Resolve a single standalone [`ModuleHir`] (convenience wrapper over [`resolve_project`]).
#[must_use]
pub fn resolve_module(hir: &ModuleHir, interner: &Interner) -> ResolvedProject {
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
    interner: &Interner,
) -> ResolvedProject {
    let mut state = ProjectState {
        defs: Vec::new(),
        file_root_defs: fx_index_map(),
        extern_fn_sources: fx_index_map(),
        type_params: Vec::new(),
        item_type_params: fx_index_map(),
        scopes: ScopeTable::default(),
        files: fx_index_map(),
        diagnostics: Vec::new(),
    };

    for &file_id in order {
        let raw = u32::try_from(state.defs.len()).unwrap_or_else(|_| {
            ice!("definition table overflow");
        });
        let id = DefId(raw);
        let span = Span::new(file_id, yuzu_base::TextRange::new(0.into(), 0.into()));
        state.defs.push(DefInfo {
            id,
            file: file_id,
            kind: DefKind::FileMod,
            name: DefName::FileRoot(file_id),
            item_id: None,
            visibility: Visibility::Public,
            owner: ScopeOwner::File(file_id),
            span,
        });
        state.file_root_defs.insert(file_id, id);
        state.scopes.ensure_scope(ScopeOwner::File(file_id));
    }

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
            type_local_candidates: fx_index_map(),
            row_uses: fx_index_map(),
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
        };

        r.collect_items(&hir.root_items, ScopeOwner::File(file_id));
        r.process_uses_fixed_point(&hir.root_items, ScopeOwner::File(file_id));
        r.resolve_items(&hir.root_items);
        r.resolve_root_stmts(&hir.root_stmts);

        let resolved_file = ResolvedFile {
            file: file_id,
            item_defs: r.item_defs,
            extern_fn_defs: r.extern_fn_defs,
            reexports: r.reexports,
            expr_res: r.expr_res,
            type_res: r.type_res,
            type_local_candidates: r.type_local_candidates,
            row_uses: r.row_uses,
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

    let mod_members = state.scopes.to_mod_members();
    let public_defs = compute_public_defs(order, &mod_members, &state.defs);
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
        mod_members,
        files: state.files,
        public_defs,
        diagnostics: state.diagnostics,
    }
}

pub(crate) struct ProjectState {
    pub(crate) defs: Vec<DefInfo>,
    pub(crate) file_root_defs: FxIndexMap<FileId, DefId>,
    pub(crate) extern_fn_sources: FxIndexMap<DefId, String>,
    pub(crate) type_params: Vec<TypeParamInfo>,
    pub(crate) item_type_params: FxIndexMap<DefId, Vec<TypeParamId>>,
    pub(crate) scopes: ScopeTable,
    pub(crate) files: FxIndexMap<FileId, ResolvedFile>,
    pub(crate) diagnostics: Vec<Diagnostic>,
}

pub(crate) struct FileResolver<'a> {
    pub(crate) hir: &'a ModuleHir,
    pub(crate) interner: &'a Interner,
    pub(crate) import_map: &'a FxIndexMap<(FileId, String), FileId>,
    pub(crate) state: &'a mut ProjectState,
    pub(crate) item_defs: FxIndexMap<ItemId, DefId>,
    pub(crate) extern_fn_defs: FxIndexMap<(ItemId, usize), DefId>,
    pub(crate) reexports: Vec<Reexport>,
    pub(crate) expr_res: FxIndexMap<ExprId, Res>,
    pub(crate) type_res: FxIndexMap<TypeExprId, Res>,
    pub(crate) type_local_candidates: FxIndexMap<TypeExprId, LocalId>,
    pub(crate) row_uses: FxIndexMap<RowUseId, TypeParamId>,
    pub(crate) try_catch_locals: FxIndexMap<ExprId, LocalId>,
    pub(crate) pat_locals: FxIndexMap<PatId, LocalId>,
    pub(crate) stmt_locals: FxIndexMap<StmtId, LocalId>,
    pub(crate) param_locals: FxIndexMap<(ItemId, usize), LocalId>,
    pub(crate) closure_param_locals: FxIndexMap<(ExprId, usize), LocalId>,
    pub(crate) assign_targets: FxIndexMap<StmtId, LocalId>,
    pub(crate) locals: Vec<LocalInfo>,
    pub(crate) scope_stack: Vec<ScopeOwner>,
    pub(crate) local_scopes: Vec<FxIndexMap<Symbol, LocalId>>,
    pub(crate) type_param_scopes: Vec<FxIndexMap<Symbol, TypeParamId>>,
}

#[cfg(test)]
mod tests {
    use yuzu_base::FileId;
    use yuzu_diagnostics::ErrorCode;
    use yuzu_hir::lower_file;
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
        let resolved = resolve_module(&lowered.hir, &interner);

        assert_eq!(resolved.diagnostics.len(), 1, "{:?}", resolved.diagnostics);
        assert_eq!(resolved.diagnostics[0].code, ErrorCode::E0203);
    }

    #[test]
    fn rejects_assignment_to_immutable_local() {
        let mut interner = Interner::new();
        let src = "fn f() -> Int { let x = 1; x = 2; x }";
        let parsed = parse(FileId::new(0), src);
        let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
        let resolved = resolve_module(&lowered.hir, &interner);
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
        let resolved = resolve_module(&lowered.hir, &interner);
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

    #[test]
    fn scope_table_detects_std_and_def_conflicts_and_converges_forward_uses() {
        let mut interner = Interner::new();
        let src = r#"
from "std:json" use Json;
pub use M::Y;

mod M {
  pub use N::X as Y;
}
mod N {
  pub const X: Int = 1;
}

fn f() -> Int { Y }
"#;
        let parsed = parse(FileId::new(0), src);
        let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
        let resolved = resolve_module(&lowered.hir, &interner);
        assert!(
            resolved.diagnostics.is_empty(),
            "{:?}",
            resolved.diagnostics
        );

        // Shadowing `Json` with a same-scope def must emit E0202.
        let conflict_src = r#"
from "std:json" use Json;
const Json: Int = 1;
"#;
        let p2 = parse(FileId::new(1), conflict_src);
        let l2 = lower_file(FileId::new(1), &p2.syntax(), &mut interner);
        let r2 = resolve_module(&l2.hir, &interner);
        assert!(
            r2.diagnostics.iter().any(|d| d.code == ErrorCode::E0202),
            "{:?}",
            r2.diagnostics
        );
    }
}
