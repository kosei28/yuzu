//! Compiler orchestration facade (`CompilerDb`), file I/O boundary, and build outputs.
//!
//! # Preconditions
//! - Orchestrates syntax -> HIR -> resolve -> typecheck -> JS codegen cleanly without cycles.
//! - Encapsulates filesystem I/O for builds while exposing pure in-memory compilation for tests.
//!
//! # Postconditions
//! - Never emits `.mjs` output when any phase produced `Severity::Error` diagnostics.
//! - Writes minimal `_std/` helper modules on demand alongside generated `.mjs`.

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};

use thiserror::Error;
use yuzu_base::{FileId, Interner, SourceFile};
use yuzu_diagnostics::{Diagnostic, DiagnosticSink};
use yuzu_hir::lower_file;
use yuzu_js::{EmitOutput, emit_module};
use yuzu_resolve::resolve_module;
use yuzu_syntax::parse;
use yuzu_ty::check_module;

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
            .any(|d| d.severity == yuzu_diagnostics::Severity::Error)
    }
}

/// Compile a single in-memory `.yuzu` source. Set `emit_js = false` for `yuzu check`.
#[must_use]
pub fn compile_source(
    name: impl Into<String>,
    source: impl Into<String>,
    emit_js: bool,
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

    let checked = check_module(&lowered.hir, &resolved, &mut interner);
    sink.extend(checked.diagnostics);

    sink.sort_deterministic();

    let emitted = if emit_js && !sink.has_errors() {
        Some(emit_module(&checked.tir, &interner))
    } else {
        None
    };

    CompileResult {
        file,
        diagnostics: sink.into_vec(),
        emitted,
    }
}

/// Build a `.yuzu` file on disk into `out_dir`, returning the path to the generated `.mjs`.
pub fn build_file(
    input_path: &Path,
    out_dir: &Path,
) -> Result<(CompileResult, Option<PathBuf>), DriverError> {
    let source = fs::read_to_string(input_path).map_err(|source| DriverError::Io {
        path: input_path.to_path_buf(),
        source,
    })?;
    let display_name = input_path.display().to_string();
    let result = compile_source(display_name, source, true);

    let Some(emitted) = &result.emitted else {
        return Ok((result, None));
    };

    fs::create_dir_all(out_dir).map_err(|source| DriverError::Io {
        path: out_dir.to_path_buf(),
        source,
    })?;

    let stem = input_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");
    let out_file = out_dir.join(format!("{stem}.mjs"));
    fs::write(&out_file, &emitted.code).map_err(|source| DriverError::Io {
        path: out_file.clone(),
        source,
    })?;

    if emitted.needs_runtime || emitted.needs_core {
        let std_dir = out_dir.join("_std");
        fs::create_dir_all(&std_dir).map_err(|source| DriverError::Io {
            path: std_dir.clone(),
            source,
        })?;
        if emitted.needs_runtime {
            let rt_path = std_dir.join("runtime.mjs");
            fs::write(&rt_path, yuzu_std::RUNTIME_MJS).map_err(|source| DriverError::Io {
                path: rt_path,
                source,
            })?;
        }
        if emitted.needs_core {
            let core_path = std_dir.join("core.mjs");
            fs::write(&core_path, yuzu_std::CORE_MJS).map_err(|source| DriverError::Io {
                path: core_path,
                source,
            })?;
        }
    }

    Ok((result, Some(out_file)))
}
