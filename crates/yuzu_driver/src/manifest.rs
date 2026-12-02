//! Minimal `yuzu.json` project manifest parser and validator (Spec §6.4).

use std::fs;
use std::path::{Path, PathBuf};

use serde::Deserialize;
use yuzu_diagnostics::{Diagnostic, ErrorCode};

fn default_src_dir() -> String {
    "src".to_owned()
}

fn default_out_dir() -> String {
    "dist".to_owned()
}

/// Minimal `yuzu.json` schema defined by Spec §6.4 (unknown fields strictly rejected with `E0002`).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Manifest {
    pub name: String,
    pub version: String,
    #[serde(default = "default_src_dir")]
    pub src_dir: String,
    #[serde(default = "default_out_dir")]
    pub out_dir: String,
}

/// Loaded project root directory paired with its validated [`Manifest`].
#[derive(Clone, Debug)]
pub struct LoadedManifest {
    pub root_dir: PathBuf,
    pub manifest_path: PathBuf,
    pub manifest: Manifest,
}

impl LoadedManifest {
    #[must_use]
    pub fn src_dir(&self) -> PathBuf {
        self.root_dir.join(&self.manifest.src_dir)
    }

    #[must_use]
    pub fn out_dir(&self) -> PathBuf {
        self.root_dir.join(&self.manifest.out_dir)
    }
}

/// Walk ancestors from `start` to find the nearest `yuzu.json`.
#[must_use]
pub fn find_manifest_path(start: &Path) -> Option<PathBuf> {
    let mut dir = if start.is_dir() {
        start.to_path_buf()
    } else {
        start.parent()?.to_path_buf()
    };
    loop {
        let candidate = dir.join("yuzu.json");
        if candidate.is_file() {
            return Some(candidate);
        }
        if !dir.pop() {
            return None;
        }
    }
}

/// Parse and validate a `yuzu.json` file, returning `E0002` diagnostic on schema violation.
pub fn load_manifest(path: &Path) -> Result<LoadedManifest, Diagnostic> {
    let raw = fs::read_to_string(path).map_err(|err| {
        Diagnostic::error(
            ErrorCode::E0002,
            format!("failed to read `{}`: {err}", path.display()),
        )
    })?;
    let manifest: Manifest = serde_json::from_str(&raw).map_err(|err| {
        Diagnostic::error(
            ErrorCode::E0002,
            format!("invalid `yuzu.json` at `{}`: {err}", path.display()),
        )
        .with_note("allowed fields: `name`, `version`, optional `srcDir` (default \"src\"), optional `outDir` (default \"dist\")")
    })?;
    if manifest.name.trim().is_empty() || manifest.version.trim().is_empty() {
        return Err(Diagnostic::error(
            ErrorCode::E0002,
            format!(
                "invalid `yuzu.json` at `{}`: `name` and `version` must be non-empty strings",
                path.display()
            ),
        ));
    }
    if manifest.src_dir.trim().is_empty() || manifest.out_dir.trim().is_empty() {
        return Err(Diagnostic::error(
            ErrorCode::E0002,
            format!(
                "invalid `yuzu.json` at `{}`: `srcDir` and `outDir` must be non-empty strings",
                path.display()
            ),
        ));
    }
    let root_dir = path
        .parent()
        .map_or_else(|| PathBuf::from("."), Path::to_path_buf);
    Ok(LoadedManifest {
        root_dir,
        manifest_path: path.to_path_buf(),
        manifest,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_unknown_fields_in_yuzu_json() {
        let tmp = std::env::temp_dir().join(format!("yuzu_manifest_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        let _ = fs::create_dir_all(&tmp);
        let path = tmp.join("yuzu.json");
        let _ = fs::write(
            &path,
            r#"{ "name": "demo", "version": "0.1.0", "extraMode": true }"#,
        );
        let err = load_manifest(&path).expect_err("unknown field must fail");
        assert_eq!(err.code, ErrorCode::E0002);

        let _ = fs::write(&path, r#"{ "name": "demo", "version": "0.1.0" }"#);
        let ok = load_manifest(&path).expect("minimal manifest must succeed");
        assert_eq!(ok.manifest.src_dir, "src");
        assert_eq!(ok.manifest.out_dir, "dist");

        for bad in [
            r#"{ "name": "demo", "version": "0.1.0", "srcDir": "" }"#,
            r#"{ "name": "demo", "version": "0.1.0", "srcDir": "   " }"#,
            r#"{ "name": "demo", "version": "0.1.0", "outDir": "" }"#,
            r#"{ "name": "demo", "version": "0.1.0", "outDir": "\t " }"#,
        ] {
            let _ = fs::write(&path, bad);
            let err = load_manifest(&path).expect_err("empty/blank srcDir/outDir must fail");
            assert_eq!(err.code, ErrorCode::E0002);
        }
        let _ = fs::remove_dir_all(&tmp);
    }
}
