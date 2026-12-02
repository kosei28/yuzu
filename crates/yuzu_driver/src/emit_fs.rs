//! Filesystem build output emission (`.mjs`, relative `extern` assets, and `_std/*.mjs`)
//! with reserved `_std/` output-path collision checks.

use std::fs;
use std::path::{Component, Path, PathBuf};

use yuzu_base::{FxIndexSet, fx_index_set};
use yuzu_diagnostics::{Diagnostic, DiagnosticSink, ErrorCode};
use yuzu_js::{STD_OUT_DIR_NAME, runtime_source};
use yuzu_std::StdRuntimeFile;
use yuzu_ty::TirItem;

use crate::graph::normalize_rel_under_root;
use crate::{DriverError, ProjectCompileResult};

pub(crate) fn is_reserved_std_out_path(rel_path: &Path) -> bool {
    matches!(
        rel_path.components().next(),
        Some(Component::Normal(c)) if c == STD_OUT_DIR_NAME
    )
}

/// Collect relative JS/MJS `extern` assets to copy alongside emitted modules, rejecting any
/// specifier that escapes `outDir`, maps under the reserved `_std/` runtime directory, collides
/// with a compiled `.mjs` module output (`E0003`), or points to a missing file (`E0001`).
pub(crate) fn collect_relative_extern_assets(
    items: &[TirItem],
    src_dir: &Path,
    out_rel_dir: &Path,
    compiled_out_paths: &FxIndexSet<PathBuf>,
    seen: &mut FxIndexSet<PathBuf>,
    out: &mut Vec<(PathBuf, PathBuf)>,
    sink: &mut DiagnosticSink,
) {
    for item in items {
        match item {
            TirItem::Mod(m) => {
                collect_relative_extern_assets(
                    &m.items,
                    src_dir,
                    out_rel_dir,
                    compiled_out_paths,
                    seen,
                    out,
                    sink,
                );
            }
            TirItem::ExternBlock(eb) if eb.from.starts_with("./") || eb.from.starts_with("../") => {
                let Some(rel_out) = normalize_rel_under_root(&out_rel_dir.join(&eb.from)) else {
                    sink.push(
                        Diagnostic::error(
                            ErrorCode::E0003,
                            format!(
                                "extern specifier `{}` resolves outside the output directory",
                                eb.from
                            ),
                        )
                        .with_note(
                            "keep relative extern assets inside the project source tree so output paths stay within `outDir`",
                        ),
                    );
                    continue;
                };
                if is_reserved_std_out_path(&rel_out) {
                    sink.push(
                        Diagnostic::error(
                            ErrorCode::E0003,
                            format!(
                                "extern asset `{}` maps to reserved runtime output path `{}`",
                                eb.from,
                                rel_out.display()
                            ),
                        )
                        .with_note(
                            "rename or move this extern asset outside the reserved `_std/` output directory",
                        ),
                    );
                    continue;
                }
                if compiled_out_paths.contains(&rel_out) {
                    sink.push(
                        Diagnostic::error(
                            ErrorCode::E0003,
                            format!(
                                "extern asset `{}` collides with compiled module output `{}`",
                                eb.from,
                                rel_out.display()
                            ),
                        )
                        .with_note(
                            "rename either the `.yuzu` source file or the extern `.mjs`/`.js` file to avoid output path collision",
                        ),
                    );
                    continue;
                }
                let src_asset = src_dir.join(&eb.from);
                if !src_asset.is_file() {
                    sink.push(
                        Diagnostic::error(
                            ErrorCode::E0001,
                            format!(
                                "extern module file `{}` not found at `{}`",
                                eb.from,
                                src_asset.display()
                            ),
                        )
                        .with_note(
                            "ensure the relative `.mjs`/`.js` extern file exists alongside the `.yuzu` source file",
                        ),
                    );
                    continue;
                }
                if seen.insert(rel_out.clone()) {
                    out.push((src_asset, rel_out));
                }
            }
            _ => {}
        }
    }
}

/// Write emitted `.mjs` files, relative `extern` assets, and minimal `_std/*.mjs` runtime helpers
/// to `out_dir`, returning the generated entry `.mjs` path.
pub(crate) fn write_build_outputs(
    result: &ProjectCompileResult,
    out_dir: &Path,
) -> Result<Option<PathBuf>, DriverError> {
    fs::create_dir_all(out_dir).map_err(|source| DriverError::Io {
        path: out_dir.to_path_buf(),
        source,
    })?;

    let mut needed_std: FxIndexSet<StdRuntimeFile> = fx_index_set();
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
        for &rt_file in &out.needed_runtime_files {
            needed_std.insert(rt_file);
        }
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

    if !needed_std.is_empty() {
        let std_dir = out_dir.join(STD_OUT_DIR_NAME);
        fs::create_dir_all(&std_dir).map_err(|source| DriverError::Io {
            path: std_dir.clone(),
            source,
        })?;
        for &file in StdRuntimeFile::all() {
            if needed_std.contains(&file) {
                let dst = std_dir.join(file.file_name());
                fs::write(&dst, runtime_source(file))
                    .map_err(|source| DriverError::Io { path: dst, source })?;
            }
        }
    }

    Ok(entry_mjs)
}
