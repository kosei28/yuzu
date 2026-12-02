//! Compiler orchestration facade (`CompilerDb`), `yuzu.json` manifest loading, multi-file
//! import DAG resolution, file I/O boundary, and build outputs.
//!
//! # Preconditions
//! - Orchestrates syntax -> HIR -> DAG -> resolve -> typecheck -> analysis -> JS codegen cleanly.
//! - Encapsulates filesystem I/O for builds while exposing pure in-memory compilation for tests.
//!
//! # Postconditions
//! - Never emits `.mjs` output when any phase produced `Severity::Error` diagnostics.
//! - Writes minimal `_std/` helper modules on demand alongside generated `.mjs`.

#![forbid(unsafe_code)]

pub mod manifest;

use std::fs;
use std::path::{Component, Path, PathBuf};

use thiserror::Error;
use yuzu_analysis::{analyze_module, analyze_project};
use yuzu_base::{
    FileId, FxIndexMap, FxIndexSet, Interner, SourceFile, Span, fx_index_map, fx_index_set,
};
use yuzu_comptime::DefaultComptimeEngine;
use yuzu_diagnostics::{Diagnostic, DiagnosticSink, ErrorCode, Severity};
use yuzu_hir::{ItemKind, ModuleHir, Visibility, lower_file};
use yuzu_js::{EmitContext, EmitOutput, ExternalDefAccess, emit_module, emit_module_with_context};
use yuzu_resolve::{
    DefId, DefKind, ImportEdge, ResolvedProject, ScopeOwner, SpecifierKind, classify_specifier,
    resolve_module, resolve_project, topo_sort_files,
};
use yuzu_syntax::parse;
use yuzu_ty::{FuelBudget, check_module_with_comptime, check_project_with_comptime};

pub use manifest::{LoadedManifest, Manifest, find_manifest_path, load_manifest};
pub use yuzu_ty::FuelBudget as ComptimeBudget;

/// Driver-level I/O or configuration error.
#[derive(Debug, Error)]
pub enum DriverError {
    #[error("I/O error at `{path}`: {source}")]
    Io {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },
}

/// Pure in-memory result of checking or compiling a single Yuzu source file.
#[derive(Clone, Debug)]
pub struct CompileResult {
    pub file: SourceFile,
    pub diagnostics: Vec<Diagnostic>,
    pub emitted: Option<EmitOutput>,
}

impl CompileResult {
    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
    }
}

/// Result of checking or building a (potentially multi-file) Yuzu compilation graph.
#[derive(Clone, Debug)]
pub struct ProjectCompileResult {
    pub files: Vec<SourceFile>,
    pub entry_file: FileId,
    pub diagnostics: Vec<Diagnostic>,
    /// Emitted JS keyed by `FileId`, paired with relative `.mjs` path under `out_dir`.
    pub emitted: FxIndexMap<FileId, (PathBuf, EmitOutput)>,
    /// Relative JS/MJS `extern` files to copy alongside emitted modules (`(src_abs, rel_out)`).
    pub extern_assets: Vec<(PathBuf, PathBuf)>,
}

/// Resolve the default `--out-dir` for `yuzu build`: uses `outDir` from the nearest `yuzu.json`
/// manifest if present and valid, falling back to `"dist"`.
#[must_use]
pub fn resolve_default_out_dir(input_path: &Path) -> PathBuf {
    let abs = fs::canonicalize(input_path).unwrap_or_else(|_| input_path.to_path_buf());
    if let Some(mpath) = find_manifest_path(&abs)
        && let Ok(loaded) = load_manifest(&mpath)
    {
        return loaded.out_dir();
    }
    PathBuf::from("dist")
}

impl ProjectCompileResult {
    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
    }
}

/// Compile a single in-memory `.yuzu` source. Set `emit_js = false` for `yuzu check`.
#[must_use]
pub fn compile_source(
    name: impl Into<String>,
    source: impl Into<String>,
    emit_js: bool,
) -> CompileResult {
    compile_source_with_budget(name, source, emit_js, FuelBudget::default())
}

/// Compile a single in-memory `.yuzu` source with an explicit [`FuelBudget`].
#[must_use]
pub fn compile_source_with_budget(
    name: impl Into<String>,
    source: impl Into<String>,
    emit_js: bool,
    budget: FuelBudget,
) -> CompileResult {
    let file_id = FileId::new(0);
    let file = SourceFile::new(file_id, name, source);
    let mut interner = Interner::new();
    let mut sink = DiagnosticSink::new();

    let parsed = parse(file_id, file.text());
    sink.extend(parsed.diagnostics().iter().cloned());

    let lowered = lower_file(file_id, &parsed.syntax(), &mut interner);
    sink.extend(lowered.diagnostics);

    let resolved = resolve_module(&lowered.hir, &interner);
    sink.extend(resolved.diagnostics.iter().cloned());

    let mut comptime = DefaultComptimeEngine::new(budget);
    let mut checked =
        check_module_with_comptime(&lowered.hir, &resolved, &mut interner, &mut comptime);
    sink.extend(checked.diagnostics);

    let analysis_diags = analyze_module(&checked.tir, &mut checked.tys, &interner);
    sink.extend(analysis_diags);

    sink.sort_deterministic();

    let emitted = if emit_js && !sink.has_errors() {
        Some(emit_module(&checked.tir, &mut checked.tys, &interner))
    } else {
        None
    };

    CompileResult {
        file,
        diagnostics: sink.into_vec(),
        emitted,
    }
}

/// Check or compile an entry `.yuzu` file on disk along with all transitively imported `.yuzu`
/// files (`./*.yuzu`, `../*.yuzu`, `#/*.yuzu`) and optional nearest `yuzu.json`.
pub fn compile_project_entry(
    entry_path: &Path,
    emit_js: bool,
) -> Result<ProjectCompileResult, DriverError> {
    compile_project_entry_with_budget(entry_path, emit_js, FuelBudget::default())
}

/// Check or compile an entry `.yuzu` project with an explicit [`FuelBudget`].
pub fn compile_project_entry_with_budget(
    entry_path: &Path,
    emit_js: bool,
    budget: FuelBudget,
) -> Result<ProjectCompileResult, DriverError> {
    let canonical_entry = canonicalize_best_effort(entry_path);
    let mut sink = DiagnosticSink::new();

    // Locate and validate nearest `yuzu.json` if present
    let loaded_manifest = if let Some(mpath) = find_manifest_path(&canonical_entry) {
        match load_manifest(&mpath) {
            Ok(m) => Some(m),
            Err(diag) => {
                sink.push(diag);
                None
            }
        }
    } else {
        None
    };

    let src_root = loaded_manifest
        .as_ref()
        .map(LoadedManifest::src_dir)
        .map(|p| canonicalize_best_effort(&p));

    let mut interner = Interner::new();
    let mut path_to_id: FxIndexMap<PathBuf, FileId> = fx_index_map();
    let mut id_to_path: FxIndexMap<FileId, PathBuf> = fx_index_map();
    let mut files: Vec<SourceFile> = Vec::new();
    let mut hirs: FxIndexMap<FileId, ModuleHir> = fx_index_map();
    let mut import_map: FxIndexMap<(FileId, String), FileId> = fx_index_map();
    let mut edges: Vec<ImportEdge> = Vec::new();
    let mut file_names: FxIndexMap<FileId, String> = fx_index_map();

    // Load entry file
    let entry_id = load_yuzu_file(
        &canonical_entry,
        &mut path_to_id,
        &mut id_to_path,
        &mut files,
        &mut hirs,
        &mut file_names,
        &mut interner,
        &mut sink,
    )?;

    // BFS transitive file discovery
    let mut queue = std::collections::VecDeque::new();
    queue.push_back(entry_id);

    while let Some(cur_id) = queue.pop_front() {
        let cur_path = id_to_path[&cur_id].clone();
        let cur_dir = cur_path
            .parent()
            .map_or_else(|| PathBuf::from("."), Path::to_path_buf);

        let raw_imports = collect_file_imports(&hirs[&cur_id]);
        for (spec, span) in raw_imports {
            let target_path = match classify_specifier(&spec) {
                SpecifierKind::Relative(rel) => normalize_path(&cur_dir.join(rel)),
                SpecifierKind::Rooted(rest) => {
                    if let Some(root) = &src_root {
                        normalize_path(&root.join(rest))
                    } else {
                        sink.push(
                            Diagnostic::error(
                                ErrorCode::E0002,
                                format!("cannot resolve `#/{rest}` without a `yuzu.json` manifest"),
                            )
                            .with_primary_label(span, "`#/` import requires `yuzu.json`"),
                        );
                        continue;
                    }
                }
                SpecifierKind::Std(_) | SpecifierKind::Npm(_) | SpecifierKind::Invalid => {
                    // Validated by `yuzu_resolve` with exact E0204 / E0205 / E0003 diagnostics
                    continue;
                }
            };

            let canonical_target = canonicalize_best_effort(&target_path);
            let target_id = if let Some(&existing) = path_to_id.get(&canonical_target) {
                existing
            } else if canonical_target.is_file() {
                let tid = load_yuzu_file(
                    &canonical_target,
                    &mut path_to_id,
                    &mut id_to_path,
                    &mut files,
                    &mut hirs,
                    &mut file_names,
                    &mut interner,
                    &mut sink,
                )?;
                queue.push_back(tid);
                tid
            } else {
                sink.push(
                    Diagnostic::error(
                        ErrorCode::E0001,
                        format!(
                            "imported module file `{spec}` not found at `{}`",
                            canonical_target.display()
                        ),
                    )
                    .with_primary_label(span, "file not found"),
                );
                continue;
            };

            import_map.insert((cur_id, spec), target_id);
            edges.push(ImportEdge {
                from: cur_id,
                to: target_id,
                span,
            });
        }
    }

    let all_ids: Vec<FileId> = files.iter().map(SourceFile::id).collect();
    let (order, dag_diags) = topo_sort_files(&all_ids, &edges, &file_names);
    sink.extend(dag_diags);

    let hir_refs: FxIndexMap<FileId, &ModuleHir> = hirs.iter().map(|(&id, h)| (id, h)).collect();
    let resolved = resolve_project(&hir_refs, &order, &import_map, &interner);
    sink.extend(resolved.diagnostics.iter().cloned());

    let mut comptime = DefaultComptimeEngine::new(budget);
    let mut checked =
        check_project_with_comptime(&hir_refs, &resolved, &mut interner, &mut comptime);
    sink.extend(checked.diagnostics.iter().cloned());

    let analysis_diags = analyze_project(&mut checked, &interner);
    sink.extend(analysis_diags);

    sink.sort_deterministic();

    let mut emitted = fx_index_map();
    let mut extern_assets: Vec<(PathBuf, PathBuf)> = Vec::new();
    if emit_js && !sink.has_errors() {
        let base_dir = compute_common_base_dir(&id_to_path, src_root.as_deref());
        let mut out_rel_paths: FxIndexMap<FileId, PathBuf> = fx_index_map();
        for (&fid, path) in &id_to_path {
            let rel = path
                .strip_prefix(&base_dir)
                .unwrap_or_else(|_| Path::new(path.file_name().unwrap_or_default()));
            let mut mjs_rel = rel.to_path_buf();
            mjs_rel.set_extension("mjs");
            if is_reserved_std_out_path(&mjs_rel) {
                sink.push(
                    Diagnostic::error(
                        ErrorCode::E0003,
                        format!(
                            "source file `{}` maps to reserved runtime output path `{}`",
                            path.display(),
                            mjs_rel.display()
                        ),
                    )
                    .with_note(
                        "rename or move this file outside the reserved `_std/` output directory",
                    ),
                );
            }
            out_rel_paths.insert(fid, mjs_rel);
        }

        if !sink.has_errors() {
            let mut export_table = build_export_access_table(&resolved, &mut checked, &interner);
            export_cross_file_specialized_privates(
                &mut checked,
                &resolved,
                &mut export_table,
                &mut interner,
            );
            let mut seen_assets = fx_index_set();
            for &fid in &order {
                let Some(tir_mod) = checked.modules.get(&fid) else {
                    continue;
                };
                let cur_rel = &out_rel_paths[&fid];
                let ctx = build_emit_context(fid, cur_rel, &out_rel_paths, &export_table);
                let out = emit_module_with_context(tir_mod, &mut checked.tys, &interner, &ctx);
                emitted.insert(fid, (cur_rel.clone(), out));

                if let Some(src_path) = id_to_path.get(&fid)
                    && let Some(src_dir) = src_path.parent()
                {
                    collect_relative_extern_assets(
                        &tir_mod.items,
                        src_dir,
                        cur_rel.parent().unwrap_or_else(|| Path::new("")),
                        &mut seen_assets,
                        &mut extern_assets,
                    );
                }
            }
        }
    }

    Ok(ProjectCompileResult {
        files,
        entry_file: entry_id,
        diagnostics: sink.into_vec(),
        emitted,
        extern_assets,
    })
}

/// Build a `.yuzu` file (and all transitive local `.yuzu` dependencies) into `out_dir`,
/// returning the path to the generated entry `.mjs`.
pub fn build_file(
    input_path: &Path,
    out_dir: &Path,
) -> Result<(ProjectCompileResult, Option<PathBuf>), DriverError> {
    build_file_with_budget(input_path, out_dir, FuelBudget::default())
}

/// Build a `.yuzu` file and all transitive local dependencies with an explicit [`FuelBudget`].
pub fn build_file_with_budget(
    input_path: &Path,
    out_dir: &Path,
    budget: FuelBudget,
) -> Result<(ProjectCompileResult, Option<PathBuf>), DriverError> {
    let result = compile_project_entry_with_budget(input_path, true, budget)?;
    if result.has_errors() || result.emitted.is_empty() {
        return Ok((result, None));
    }

    fs::create_dir_all(out_dir).map_err(|source| DriverError::Io {
        path: out_dir.to_path_buf(),
        source,
    })?;

    let mut any_runtime = false;
    let mut any_core = false;
    let mut any_async = false;
    let mut any_json = false;
    let mut entry_mjs = None;

    for (&fid, (rel_path, out)) in &result.emitted {
        let full_out = out_dir.join(rel_path);
        if let Some(parent) = full_out.parent() {
            fs::create_dir_all(parent).map_err(|source| DriverError::Io {
                path: parent.to_path_buf(),
                source,
            })?;
        }
        fs::write(&full_out, &out.code).map_err(|source| DriverError::Io {
            path: full_out.clone(),
            source,
        })?;
        any_runtime |= out.needs_runtime;
        any_core |= out.needs_core;
        any_async |= out.needs_async;
        any_json |= out.needs_json;
        if fid == result.entry_file {
            entry_mjs = Some(full_out);
        }
    }

    for (src_asset, rel_out) in &result.extern_assets {
        let full_dst = out_dir.join(rel_out);
        let same_file = fs::canonicalize(src_asset)
            .ok()
            .zip(fs::canonicalize(&full_dst).ok())
            .is_some_and(|(a, b)| a == b);
        if !same_file {
            if let Some(parent) = full_dst.parent() {
                fs::create_dir_all(parent).map_err(|source| DriverError::Io {
                    path: parent.to_path_buf(),
                    source,
                })?;
            }
            fs::copy(src_asset, &full_dst).map_err(|source| DriverError::Io {
                path: full_dst,
                source,
            })?;
        }
    }

    if any_runtime || any_core || any_async || any_json {
        let std_dir = out_dir.join("_std");
        fs::create_dir_all(&std_dir).map_err(|source| DriverError::Io {
            path: std_dir.clone(),
            source,
        })?;
        if any_runtime || any_json || any_async {
            let rt_path = std_dir.join("runtime.mjs");
            fs::write(&rt_path, yuzu_std::RUNTIME_MJS).map_err(|source| DriverError::Io {
                path: rt_path,
                source,
            })?;
        }
        if any_core {
            let core_path = std_dir.join("core.mjs");
            fs::write(&core_path, yuzu_std::CORE_MJS).map_err(|source| DriverError::Io {
                path: core_path,
                source,
            })?;
        }
        if any_async {
            let async_path = std_dir.join("async.mjs");
            fs::write(&async_path, yuzu_std::ASYNC_MJS).map_err(|source| DriverError::Io {
                path: async_path,
                source,
            })?;
        }
        if any_json {
            let json_path = std_dir.join("json_bridge.mjs");
            fs::write(&json_path, yuzu_std::JSON_BRIDGE_MJS).map_err(|source| DriverError::Io {
                path: json_path,
                source,
            })?;
        }
    }

    Ok((result, entry_mjs))
}

#[allow(clippy::too_many_arguments)]
fn load_yuzu_file(
    path: &Path,
    path_to_id: &mut FxIndexMap<PathBuf, FileId>,
    id_to_path: &mut FxIndexMap<FileId, PathBuf>,
    files: &mut Vec<SourceFile>,
    hirs: &mut FxIndexMap<FileId, ModuleHir>,
    file_names: &mut FxIndexMap<FileId, String>,
    interner: &mut Interner,
    sink: &mut DiagnosticSink,
) -> Result<FileId, DriverError> {
    let source = fs::read_to_string(path).map_err(|source| DriverError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    let id = FileId::new(u32::try_from(files.len()).unwrap_or(u32::MAX));
    let display_name = path.display().to_string();
    let sf = SourceFile::new(id, display_name.clone(), source);

    let parsed = parse(id, sf.text());
    sink.extend(parsed.diagnostics().iter().cloned());

    let lowered = lower_file(id, &parsed.syntax(), interner);
    sink.extend(lowered.diagnostics);

    path_to_id.insert(path.to_path_buf(), id);
    id_to_path.insert(id, path.to_path_buf());
    file_names.insert(id, display_name);
    files.push(sf);
    hirs.insert(id, lowered.hir);
    Ok(id)
}

fn collect_file_imports(hir: &ModuleHir) -> Vec<(String, Span)> {
    let mut out = Vec::new();
    collect_imports_in_items(hir, &hir.root_items, &mut out);
    out
}

fn collect_imports_in_items(
    hir: &ModuleHir,
    items: &[yuzu_hir::ItemId],
    out: &mut Vec<(String, Span)>,
) {
    for &item_id in items {
        match &hir.items[item_id].kind {
            ItemKind::Mod(m) => collect_imports_in_items(hir, &m.items, out),
            ItemKind::Use(u) => {
                if let Some(src) = &u.from {
                    let span = Span::new(hir.file, src.range);
                    out.push((src.specifier.clone(), span));
                }
            }
            _ => {}
        }
    }
}

/// When a cross-file `pub fn<comptime T: type>` is specialized into a caller file, its body
/// may legally reference private helper functions or `const`s defined in the template's module.
/// Synthesize internal `$yuzu_priv_<id>` exports on the defining file so ESM links cleanly.
fn export_cross_file_specialized_privates(
    checked: &mut yuzu_ty::TirProject,
    resolved: &ResolvedProject,
    export_table: &mut FxIndexMap<DefId, (FileId, String, Vec<String>)>,
    interner: &mut Interner,
) {
    let mut needed: Vec<(FileId, DefId)> = Vec::new();
    for (&cur_file, tir_mod) in &checked.modules {
        let mut refs = Vec::new();
        collect_def_refs_in_items(&tir_mod.items, &mut refs);
        for def_id in refs {
            if export_table.contains_key(&def_id) {
                continue;
            }
            if let Some(def_info) = resolved.defs.get(def_id.0 as usize)
                && def_info.file != cur_file
                && matches!(
                    def_info.kind,
                    DefKind::Fn | DefKind::ExternFn | DefKind::Const
                )
            {
                needed.push((def_info.file, def_id));
            }
        }
    }
    for (owner_file, def_id) in needed {
        if export_table.contains_key(&def_id) {
            continue;
        }
        let alias_str = format!("$yuzu_priv_{}", def_id.0);
        let alias_sym = interner.intern(&alias_str);
        if let Some(owner_mod) = checked.modules.get_mut(&owner_file) {
            owner_mod.reexports.push(yuzu_ty::TirReexport {
                owner: ScopeOwner::File(owner_file),
                target: def_id,
                alias: alias_sym,
                from_file: None,
                is_namespace: false,
            });
            export_table.insert(def_id, (owner_file, alias_str, Vec::new()));
        }
    }
}

fn collect_def_refs_in_items(items: &[yuzu_ty::TirItem], out: &mut Vec<DefId>) {
    for item in items {
        match item {
            yuzu_ty::TirItem::Mod(m) => collect_def_refs_in_items(&m.items, out),
            yuzu_ty::TirItem::Const(c) => collect_def_refs_in_expr(&c.value, out),
            yuzu_ty::TirItem::Fn(f) => collect_def_refs_in_expr(&f.body, out),
            yuzu_ty::TirItem::ExternBlock(_) => {}
        }
    }
}

fn collect_def_refs_in_expr(expr: &yuzu_ty::TirExpr, out: &mut Vec<DefId>) {
    match &expr.kind {
        yuzu_ty::TirExprKind::DefRef(d) => out.push(*d),
        yuzu_ty::TirExprKind::Variant { payload, .. } => {
            if let Some(p) = payload {
                collect_def_refs_in_expr(p, out);
            }
        }
        yuzu_ty::TirExprKind::Record { spread, fields } => {
            if let Some(s) = spread {
                collect_def_refs_in_expr(s, out);
            }
            for (_, v) in fields {
                collect_def_refs_in_expr(v, out);
            }
        }
        yuzu_ty::TirExprKind::Array(xs) | yuzu_ty::TirExprKind::Tuple(xs) => {
            for x in xs {
                collect_def_refs_in_expr(x, out);
            }
        }
        yuzu_ty::TirExprKind::Unary { expr: inner, .. }
        | yuzu_ty::TirExprKind::Throw(inner)
        | yuzu_ty::TirExprKind::Await(inner)
        | yuzu_ty::TirExprKind::Field { base: inner, .. }
        | yuzu_ty::TirExprKind::EffectAdapt { inner, .. }
        | yuzu_ty::TirExprKind::Closure { body: inner, .. } => {
            collect_def_refs_in_expr(inner, out);
        }
        yuzu_ty::TirExprKind::Binary { lhs, rhs, .. } => {
            collect_def_refs_in_expr(lhs, out);
            collect_def_refs_in_expr(rhs, out);
        }
        yuzu_ty::TirExprKind::Call { callee, args, .. } => {
            collect_def_refs_in_expr(callee, out);
            for a in args {
                collect_def_refs_in_expr(a, out);
            }
        }
        yuzu_ty::TirExprKind::Block { stmts, tail } => {
            for s in stmts {
                collect_def_refs_in_stmt(s, out);
            }
            if let Some(t) = tail {
                collect_def_refs_in_expr(t, out);
            }
        }
        yuzu_ty::TirExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_def_refs_in_expr(cond, out);
            collect_def_refs_in_expr(then_branch, out);
            if let Some(e) = else_branch {
                collect_def_refs_in_expr(e, out);
            }
        }
        yuzu_ty::TirExprKind::Match {
            scrutinee, arms, ..
        } => {
            collect_def_refs_in_expr(scrutinee, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_def_refs_in_expr(g, out);
                }
                collect_def_refs_in_expr(&arm.body, out);
            }
        }
        yuzu_ty::TirExprKind::Try { body, arms, .. } => {
            collect_def_refs_in_expr(body, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_def_refs_in_expr(g, out);
                }
                collect_def_refs_in_expr(&arm.body, out);
            }
        }
        yuzu_ty::TirExprKind::Provide { env, body, .. } => {
            collect_def_refs_in_expr(env, out);
            collect_def_refs_in_expr(body, out);
        }
        yuzu_ty::TirExprKind::Literal(_)
        | yuzu_ty::TirExprKind::Local(_)
        | yuzu_ty::TirExprKind::StdBuiltin(_)
        | yuzu_ty::TirExprKind::PerformAsk
        | yuzu_ty::TirExprKind::Error => {}
    }
}

fn collect_def_refs_in_stmt(stmt: &yuzu_ty::TirStmt, out: &mut Vec<DefId>) {
    match stmt {
        yuzu_ty::TirStmt::Let { value, .. }
        | yuzu_ty::TirStmt::Assign { value, .. }
        | yuzu_ty::TirStmt::Expr(value)
        | yuzu_ty::TirStmt::Throw(value) => collect_def_refs_in_expr(value, out),
        yuzu_ty::TirStmt::For { iter, body, .. } => {
            collect_def_refs_in_expr(iter, out);
            collect_def_refs_in_expr(body, out);
        }
        yuzu_ty::TirStmt::While { cond, body } => {
            collect_def_refs_in_expr(cond, out);
            collect_def_refs_in_expr(body, out);
        }
        yuzu_ty::TirStmt::Return(e) => {
            if let Some(expr) = e {
                collect_def_refs_in_expr(expr, out);
            }
        }
        yuzu_ty::TirStmt::Break | yuzu_ty::TirStmt::Continue => {}
    }
}

fn is_reserved_std_out_path(rel_path: &Path) -> bool {
    matches!(
        rel_path.components().next(),
        Some(std::path::Component::Normal(c)) if c == "_std"
    )
}

fn normalize_rel_under_root(rel: &Path) -> Option<PathBuf> {
    let mut out = PathBuf::new();
    for comp in rel.components() {
        match comp {
            std::path::Component::CurDir => {}
            std::path::Component::Normal(s) => out.push(s),
            std::path::Component::ParentDir => {
                if !out.pop() {
                    return None;
                }
            }
            std::path::Component::RootDir | std::path::Component::Prefix(_) => return None,
        }
    }
    Some(out)
}

fn collect_relative_extern_assets(
    items: &[yuzu_ty::TirItem],
    src_dir: &Path,
    out_rel_dir: &Path,
    seen: &mut FxIndexSet<PathBuf>,
    out: &mut Vec<(PathBuf, PathBuf)>,
) {
    for item in items {
        match item {
            yuzu_ty::TirItem::Mod(m) => {
                collect_relative_extern_assets(&m.items, src_dir, out_rel_dir, seen, out);
            }
            yuzu_ty::TirItem::ExternBlock(eb)
                if eb.from.starts_with("./") || eb.from.starts_with("../") =>
            {
                let src_asset = src_dir.join(&eb.from);
                if src_asset.is_file()
                    && let Some(rel_out) = normalize_rel_under_root(&out_rel_dir.join(&eb.from))
                    && seen.insert(rel_out.clone())
                {
                    out.push((src_asset, rel_out));
                }
            }
            _ => {}
        }
    }
}

fn build_export_access_table(
    resolved: &ResolvedProject,
    checked: &mut yuzu_ty::TirProject,
    interner: &Interner,
) -> FxIndexMap<DefId, (FileId, String, Vec<String>)> {
    // Root `pub async fn` and `pub extern` async/Task-returning functions emit BOTH an internal
    // `$yuzu_async_<id>` export (returning `$yuzuTask`, immune to Promise assimilation) and a
    // standard JS `export async function <name>` wrapper. Cross-file Yuzu callers import the
    // internal `$yuzu_async_<id>` binding directly.
    let mut root_async_defs = fx_index_set();
    for tir_mod in checked.modules.values() {
        for item in &tir_mod.items {
            match item {
                yuzu_ty::TirItem::Fn(f) if f.visibility == Visibility::Public && f.is_async => {
                    root_async_defs.insert(f.def_id);
                }
                yuzu_ty::TirItem::ExternBlock(eb) => {
                    for ef in &eb.fns {
                        if ef.visibility == Visibility::Public
                            && (ef.is_async || yuzu_js::extern_returns_task(ef, &mut checked.tys))
                        {
                            root_async_defs.insert(ef.def_id);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let mut table = fx_index_map();
    for &file_id in &resolved.order {
        let Some(root_members) = resolved.mod_members.get(&ScopeOwner::File(file_id)) else {
            continue;
        };
        for (&sym, member) in root_members {
            if member.visibility != Visibility::Public {
                continue;
            }
            let root_name = if root_async_defs.contains(&member.def_id) {
                format!("$yuzu_async_{}", member.def_id.0)
            } else {
                interner.resolve(sym).to_owned()
            };
            // Only record items that actually live in `file_id` (or are directly re-exported)
            table
                .entry(member.def_id)
                .or_insert_with(|| (file_id, root_name.clone(), Vec::new()));
            if member.kind == DefKind::Mod {
                let mut walker = NestedExportWalker {
                    resolved,
                    interner,
                    file_id,
                    root_name: &root_name,
                    chain: Vec::new(),
                    visited: fx_index_set(),
                    table: &mut table,
                };
                walker.visit(member.def_id);
            }
        }
    }
    table
}

struct NestedExportWalker<'a> {
    resolved: &'a ResolvedProject,
    interner: &'a Interner,
    file_id: FileId,
    root_name: &'a str,
    chain: Vec<String>,
    visited: FxIndexSet<DefId>,
    table: &'a mut FxIndexMap<DefId, (FileId, String, Vec<String>)>,
}

impl NestedExportWalker<'_> {
    fn visit(&mut self, mod_def: DefId) {
        if !self.visited.insert(mod_def) {
            return;
        }
        let Some(members) = self
            .resolved
            .mod_members
            .get(&ScopeOwner::InlineMod(mod_def))
        else {
            return;
        };
        for (&sym, member) in members {
            if member.visibility != Visibility::Public {
                continue;
            }
            let seg = self.interner.resolve(sym).to_owned();
            self.chain.push(seg);
            self.table
                .entry(member.def_id)
                .or_insert_with(|| (self.file_id, self.root_name.to_owned(), self.chain.clone()));
            if member.kind == DefKind::Mod {
                self.visit(member.def_id);
            }
            self.chain.pop();
        }
    }
}

fn build_emit_context(
    cur_file: FileId,
    cur_rel: &Path,
    out_rel_paths: &FxIndexMap<FileId, PathBuf>,
    export_table: &FxIndexMap<DefId, (FileId, String, Vec<String>)>,
) -> EmitContext {
    let depth = cur_rel.parent().map_or(0, |p| {
        p.components()
            .filter(|c| matches!(c, Component::Normal(_)))
            .count()
    });
    let std_import_prefix = if depth == 0 {
        "./_std/".to_owned()
    } else {
        format!("{}_std/", "../".repeat(depth))
    };

    let mut file_import_paths = fx_index_map();
    for (&fid, target_rel) in out_rel_paths {
        if fid != cur_file {
            file_import_paths.insert(fid, relative_posix_path(cur_rel, target_rel));
        }
    }

    let mut external_defs = fx_index_map();
    for (&def_id, (owner_file, root_export, member_chain)) in export_table {
        if *owner_file != cur_file
            && let Some(import_from) = file_import_paths.get(owner_file)
        {
            external_defs.insert(
                def_id,
                ExternalDefAccess {
                    import_from: import_from.clone(),
                    root_export: root_export.clone(),
                    member_chain: member_chain.clone(),
                },
            );
        }
    }

    EmitContext {
        std_import_prefix,
        external_defs,
        file_import_paths,
    }
}

fn relative_posix_path(from_file: &Path, to_file: &Path) -> String {
    let from_dir = from_file.parent().unwrap_or_else(|| Path::new(""));
    let from_parts: Vec<&std::ffi::OsStr> = from_dir
        .components()
        .filter_map(|c| match c {
            Component::Normal(s) => Some(s),
            _ => None,
        })
        .collect();
    let to_parts: Vec<&std::ffi::OsStr> = to_file
        .components()
        .filter_map(|c| match c {
            Component::Normal(s) => Some(s),
            _ => None,
        })
        .collect();

    let common = from_parts
        .iter()
        .zip(&to_parts)
        .take_while(|(a, b)| a == b)
        .count();

    let mut segs = Vec::new();
    for _ in common..from_parts.len() {
        segs.push("..".to_owned());
    }
    for part in &to_parts[common..] {
        segs.push(part.to_string_lossy().into_owned());
    }
    let joined = segs.join("/");
    if joined.starts_with("../") {
        joined
    } else {
        format!("./{joined}")
    }
}

fn compute_common_base_dir(
    id_to_path: &FxIndexMap<FileId, PathBuf>,
    src_root: Option<&Path>,
) -> PathBuf {
    if let Some(root) = src_root
        && id_to_path.values().all(|p| p.starts_with(root))
    {
        return root.to_path_buf();
    }
    let mut dirs = id_to_path
        .values()
        .map(|p| p.parent().unwrap_or_else(|| Path::new(".")).to_path_buf());
    let Some(mut common) = dirs.next() else {
        return PathBuf::from(".");
    };
    for d in dirs {
        while !d.starts_with(&common) {
            if !common.pop() {
                break;
            }
        }
    }
    common
}

fn canonicalize_best_effort(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| normalize_path(path))
}

fn normalize_path(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other),
        }
    }
    out
}
