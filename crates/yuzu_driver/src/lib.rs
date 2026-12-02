//! Compiler orchestration facade, `yuzu.json` manifest loading, multi-file import DAG
//! resolution, file I/O boundary, and build outputs.
//!
//! # Preconditions
//! - Orchestrates syntax -> HIR -> DAG -> resolve -> typecheck -> analysis -> JS codegen cleanly.
//! - Encapsulates filesystem I/O for builds while exposing pure in-memory compilation for tests.
//!
//! # Postconditions
//! - Never emits `.mjs` output when any phase produced `Severity::Error` diagnostics.
//! - Writes minimal `_std/` helper modules on demand alongside generated `.mjs`.

#![forbid(unsafe_code)]

mod emit_fs;
mod graph;
pub mod manifest;

use std::path::{Path, PathBuf};

use thiserror::Error;
use yuzu_analysis::{analyze_module, analyze_project};
use yuzu_base::{FileId, FxIndexMap, Interner, SourceFile, fx_index_map, fx_index_set};
use yuzu_comptime::DefaultComptimeEngine;
use yuzu_diagnostics::{Diagnostic, DiagnosticSink, ErrorCode, Severity};
use yuzu_hir::{ModuleHir, lower_file};
use yuzu_js::{EmitOutput, emit_module, emit_module_with_context, plan_project_links};
use yuzu_resolve::{resolve_module, resolve_project, topo_sort_files};
use yuzu_syntax::parse;
use yuzu_ty::{FuelBudget, check_module_with_comptime, check_project_with_comptime};

pub use manifest::{LoadedManifest, Manifest, find_manifest_path, load_manifest};
pub use yuzu_ty::FuelBudget as ComptimeBudget;

use crate::emit_fs::{
    collect_relative_extern_assets, is_reserved_std_out_path, write_build_outputs,
};
use crate::graph::{ModuleGraph, canonicalize_best_effort};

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
    /// Default output directory resolved from the nearest `yuzu.json` (or `"dist"`).
    pub default_out_dir: PathBuf,
    pub diagnostics: Vec<Diagnostic>,
    /// Emitted JS keyed by `FileId`, paired with relative `.mjs` path under `out_dir`.
    pub emitted: FxIndexMap<FileId, (PathBuf, EmitOutput)>,
    /// Relative JS/MJS `extern` files to copy alongside emitted modules (`(src_abs, rel_out)`).
    pub extern_assets: Vec<(PathBuf, PathBuf)>,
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
    let default_out_dir = loaded_manifest
        .as_ref()
        .map_or_else(|| PathBuf::from("dist"), LoadedManifest::out_dir);

    let mut graph = ModuleGraph::discover(&canonical_entry, src_root.as_deref(), &mut sink)?;

    let all_ids: Vec<FileId> = graph.files.iter().map(SourceFile::id).collect();
    let (order, dag_diags) = topo_sort_files(&all_ids, &graph.edges, &graph.file_names);
    sink.extend(dag_diags);

    let hir_refs: FxIndexMap<FileId, &ModuleHir> =
        graph.hirs.iter().map(|(&id, h)| (id, h)).collect();
    let resolved = resolve_project(&hir_refs, &order, &graph.import_map, &graph.interner);
    sink.extend(resolved.diagnostics.iter().cloned());

    let mut comptime = DefaultComptimeEngine::new(budget);
    let mut checked =
        check_project_with_comptime(&hir_refs, &resolved, &mut graph.interner, &mut comptime);
    sink.extend(checked.diagnostics.iter().cloned());

    let analysis_diags = analyze_project(&mut checked, &graph.interner);
    sink.extend(analysis_diags);

    sink.sort_deterministic();

    let mut emitted = fx_index_map();
    let mut extern_assets: Vec<(PathBuf, PathBuf)> = Vec::new();
    if !sink.has_errors() {
        let base_dir = graph.compute_common_base_dir(src_root.as_deref());
        let mut out_rel_paths: FxIndexMap<FileId, PathBuf> = fx_index_map();
        for (&fid, path) in &graph.id_to_path {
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
            let compiled_out_paths: yuzu_base::FxIndexSet<PathBuf> =
                out_rel_paths.values().cloned().collect();
            let mut seen_assets = fx_index_set();
            for &fid in &order {
                let Some(tir_mod) = checked.modules.get(&fid) else {
                    continue;
                };
                let cur_rel = &out_rel_paths[&fid];
                if let Some(src_path) = graph.id_to_path.get(&fid)
                    && let Some(src_dir) = src_path.parent()
                {
                    collect_relative_extern_assets(
                        &tir_mod.items,
                        src_dir,
                        cur_rel.parent().unwrap_or_else(|| Path::new("")),
                        &compiled_out_paths,
                        &mut seen_assets,
                        &mut extern_assets,
                        &mut sink,
                    );
                }
            }
        }

        if sink.has_errors() {
            extern_assets.clear();
            sink.sort_deterministic();
        } else if emit_js {
            let link_plan = plan_project_links(&mut checked, &graph.interner, &out_rel_paths);
            for &fid in &order {
                let Some(tir_mod) = checked.modules.get(&fid) else {
                    continue;
                };
                let cur_rel = &out_rel_paths[&fid];
                if let Some(ctx) = link_plan.contexts.get(&fid) {
                    let out =
                        emit_module_with_context(tir_mod, &mut checked.tys, &graph.interner, ctx);
                    emitted.insert(fid, (cur_rel.clone(), out));
                }
            }
        } else {
            extern_assets.clear();
        }
    }

    Ok(ProjectCompileResult {
        files: graph.files,
        entry_file: graph.entry_id,
        default_out_dir,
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
    build_file_with_budget(input_path, Some(out_dir), FuelBudget::default())
}

/// Build a `.yuzu` file and all transitive local dependencies with an explicit [`FuelBudget`].
/// When `out_dir` is `None`, uses `outDir` from the nearest `yuzu.json` (or `"dist"`).
pub fn build_file_with_budget(
    input_path: &Path,
    out_dir: Option<&Path>,
    budget: FuelBudget,
) -> Result<(ProjectCompileResult, Option<PathBuf>), DriverError> {
    let result = compile_project_entry_with_budget(input_path, true, budget)?;
    if result.has_errors() || result.emitted.is_empty() {
        return Ok((result, None));
    }
    let effective_out = out_dir.unwrap_or(&result.default_out_dir);
    let entry_mjs = write_build_outputs(&result, effective_out)?;
    Ok((result, entry_mjs))
}

#[cfg(test)]
mod tests {
    use std::fs;

    use super::*;

    #[test]
    fn rejects_relative_extern_asset_colliding_with_reserved_std_dir() {
        let root = std::env::temp_dir().join(format!(
            "yuzu_driver_std_extern_collision_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(root.join("src/_std")).expect("mkdir");
        fs::write(
            root.join("src/_std/runtime.mjs"),
            "export function evil() { return 1; }\n",
        )
        .expect("write extern");
        let entry = root.join("src/main.yuzu");
        fs::write(
            &entry,
            r#"
from "./_std/runtime.mjs" extern {
  fn evil() -> Int;
}

pub fn main() -> Int {
  evil()
}
"#,
        )
        .expect("write entry");

        let (res, out_path) =
            build_file(&entry, &root.join("dist")).expect("driver build should return diagnostics");
        assert!(out_path.is_none());
        assert!(
            res.diagnostics.iter().any(|d| d.code == ErrorCode::E0003),
            "expected E0003 for extern asset colliding with _std/, got: {:?}",
            res.diagnostics
        );
        assert!(
            !root.join("dist/_std/runtime.mjs").exists(),
            "must not write colliding extern asset into dist/_std/"
        );
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn rejects_extern_escape_missing_std_target_and_compiled_mjs_collision() {
        let root = std::env::temp_dir().join(format!(
            "yuzu_driver_extern_boundary_checks_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(root.join("src")).expect("mkdir");

        // 1. Escaping `outDir` via `../outside.mjs` (even when file does not exist).
        let esc_entry = root.join("src/esc.yuzu");
        fs::write(
            &esc_entry,
            "from \"../outside.mjs\" extern { fn f() -> Int; }\npub fn main() -> Int { f() }\n",
        )
        .expect("write esc");
        let (res_esc, out_esc) = build_file(&esc_entry, &root.join("dist_esc")).expect("build esc");
        assert!(out_esc.is_none());
        assert!(
            res_esc
                .diagnostics
                .iter()
                .any(|d| d.code == ErrorCode::E0003),
            "expected E0003 for outDir escape, got {:?}",
            res_esc.diagnostics
        );

        // 2. Targeting `_std/` even when the source asset does not exist on disk.
        let std_entry = root.join("src/std_missing.yuzu");
        fs::write(
            &std_entry,
            "from \"./_std/missing.mjs\" extern { fn f() -> Int; }\npub fn main() -> Int { f() }\n",
        )
        .expect("write std_missing");
        let (res_std, out_std) = build_file(&std_entry, &root.join("dist_std")).expect("build std");
        assert!(out_std.is_none());
        assert!(
            res_std
                .diagnostics
                .iter()
                .any(|d| d.code == ErrorCode::E0003),
            "expected E0003 for missing _std/ extern target, got {:?}",
            res_std.diagnostics
        );

        // 3. Relative extern colliding with a compiled `.yuzu` module output (`helper.mjs`).
        fs::write(root.join("src/helper.yuzu"), "pub fn ok() -> Int { 1 }\n")
            .expect("write helper");
        fs::write(
            root.join("src/helper.mjs"),
            "export function hijack() { return 9; }\n",
        )
        .expect("write helper.mjs");
        let col_entry = root.join("src/col.yuzu");
        fs::write(
            &col_entry,
            "from \"./helper.yuzu\" use { ok };\nfrom \"./helper.mjs\" extern { fn hijack() -> Int; }\npub fn main() -> Int { ok() + hijack() }\n",
        )
        .expect("write col");
        let (res_col, out_col) = build_file(&col_entry, &root.join("dist_col")).expect("build col");
        assert!(out_col.is_none());
        assert!(
            res_col
                .diagnostics
                .iter()
                .any(|d| d.code == ErrorCode::E0003),
            "expected E0003 for compiled .mjs collision, got {:?}",
            res_col.diagnostics
        );

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn check_matches_build_for_output_path_boundaries_and_missing_relative_extern() {
        let root = std::env::temp_dir().join(format!(
            "yuzu_driver_check_build_parity_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(root.join("src/_std")).expect("mkdir");

        // 1. Source file under `_std/` must emit E0003 in `check` (`emit_js = false`).
        let std_src = root.join("src/_std/bad.yuzu");
        fs::write(&std_src, "pub fn main() -> Int { 1 }\n").expect("write bad.yuzu");
        let std_entry = root.join("src/use_std_src.yuzu");
        fs::write(
            &std_entry,
            "from \"./_std/bad.yuzu\" use { main as bad };\npub fn main() -> Int { bad() }\n",
        )
        .expect("write use_std_src");
        let check_std = compile_project_entry(&std_entry, false).expect("check _std src");
        assert!(
            check_std
                .diagnostics
                .iter()
                .any(|d| d.code == ErrorCode::E0003),
            "expected E0003 in check for _std/ source collision, got: {:?}",
            check_std.diagnostics
        );
        assert!(check_std.emitted.is_empty());
        assert!(check_std.extern_assets.is_empty());

        // 2. Relative extern escaping `outDir` must emit E0003 in `check`.
        let esc_entry = root.join("src/esc.yuzu");
        fs::write(
            &esc_entry,
            "from \"../outside.mjs\" extern { fn f() -> Int; }\npub fn main() -> Int { f() }\n",
        )
        .expect("write esc");
        let check_esc = compile_project_entry(&esc_entry, false).expect("check esc");
        assert!(
            check_esc
                .diagnostics
                .iter()
                .any(|d| d.code == ErrorCode::E0003),
            "expected E0003 in check for outDir escape, got: {:?}",
            check_esc.diagnostics
        );

        // 3. Missing relative `.mjs` extern must emit E0001 in both `check` and `build`.
        let missing_entry = root.join("src/missing_ext.yuzu");
        fs::write(
            &missing_entry,
            "from \"./does_not_exist.mjs\" extern { fn f() -> Int; }\npub fn main() -> Int { f() }\n",
        )
        .expect("write missing_ext");
        let check_missing =
            compile_project_entry(&missing_entry, false).expect("check missing extern");
        assert!(
            check_missing
                .diagnostics
                .iter()
                .any(|d| d.code == ErrorCode::E0001),
            "expected E0001 in check for missing relative extern, got: {:?}",
            check_missing.diagnostics
        );
        let (build_missing, build_out) =
            build_file(&missing_entry, &root.join("dist")).expect("build missing extern");
        assert!(build_out.is_none());
        assert!(
            build_missing
                .diagnostics
                .iter()
                .any(|d| d.code == ErrorCode::E0001),
            "expected E0001 in build for missing relative extern, got: {:?}",
            build_missing.diagnostics
        );

        let _ = fs::remove_dir_all(&root);
    }
}
