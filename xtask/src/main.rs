//! Development and CI fitness-function runner (`cargo xtask <cmd>`).
//!
//! Enforces architectural invariants defined in `docs/architecture/directory-structure.md`
//! and `docs/contributing/standards.md`.

#![forbid(unsafe_code)]
#![allow(clippy::print_stdout, clippy::print_stderr)]

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};
use cargo_metadata::MetadataCommand;

fn main() -> Result<()> {
    let mut args = env::args().skip(1);
    match args.next().as_deref() {
        Some("arch-check") => run_arch_check(),
        Some(other) => bail!("unknown xtask command `{other}`. Available: arch-check"),
        None => bail!("missing xtask command. Available: arch-check"),
    }
}

fn run_arch_check() -> Result<()> {
    let metadata = MetadataCommand::new()
        .no_deps()
        .exec()
        .context("failed to execute `cargo metadata`")?;
    let root = PathBuf::from(metadata.workspace_root.as_str());

    let mut violations = Vec::new();
    check_crate_dag(&metadata, &mut violations);
    check_external_encapsulation(&metadata, &mut violations);
    check_markdown_links(&root, &mut violations)?;
    check_no_unreviewed_snapshots(&root, &mut violations)?;
    check_error_codes_covered(&root, &mut violations)?;

    if !violations.is_empty() {
        eprintln!("arch-check FAILED with {} violation(s):", violations.len());
        for v in &violations {
            eprintln!("  - {v}");
        }
        bail!("architecture fitness check failed");
    }

    println!(
        "arch-check PASSED (crate DAG, external encapsulation, markdown links, snapshots, error codes)"
    );
    Ok(())
}

/// Allowed internal `yuzu_*` dependencies per crate, matching `docs/architecture/directory-structure.md`.
fn allowed_internal_deps(crate_name: &str) -> Option<&'static [&'static str]> {
    match crate_name {
        "yuzu_base" => Some(&[]),
        "yuzu_diagnostics" => Some(&["yuzu_base"]),
        "yuzu_syntax" => Some(&["yuzu_base", "yuzu_diagnostics"]),
        "yuzu_hir" => Some(&["yuzu_base", "yuzu_diagnostics", "yuzu_syntax"]),
        "yuzu_std" => Some(&["yuzu_base"]),
        "yuzu_resolve" => Some(&["yuzu_base", "yuzu_diagnostics", "yuzu_hir", "yuzu_std"]),
        "yuzu_ty" => Some(&["yuzu_base", "yuzu_diagnostics", "yuzu_hir", "yuzu_resolve"]),
        "yuzu_comptime" => Some(&[
            "yuzu_base",
            "yuzu_diagnostics",
            "yuzu_hir",
            "yuzu_resolve",
            "yuzu_ty",
        ]),
        "yuzu_analysis" => Some(&["yuzu_base", "yuzu_diagnostics", "yuzu_hir", "yuzu_ty"]),
        "yuzu_js" => Some(&[
            "yuzu_base",
            "yuzu_diagnostics",
            "yuzu_hir",
            "yuzu_ty",
            "yuzu_analysis",
            "yuzu_std",
        ]),
        "yuzu_driver" => Some(&[
            "yuzu_base",
            "yuzu_diagnostics",
            "yuzu_syntax",
            "yuzu_hir",
            "yuzu_std",
            "yuzu_resolve",
            "yuzu_ty",
            "yuzu_comptime",
            "yuzu_analysis",
            "yuzu_js",
        ]),
        "yuzu_cli" => Some(&["yuzu_base", "yuzu_diagnostics", "yuzu_driver"]),
        "yuzu_test_harness" => Some(&["yuzu_base", "yuzu_diagnostics"]),
        _ => None,
    }
}

fn check_crate_dag(metadata: &cargo_metadata::Metadata, violations: &mut Vec<String>) {
    for pkg in &metadata.packages {
        let name = pkg.name.as_str();
        if !name.starts_with("yuzu_") {
            continue;
        }
        let Some(allowed) = allowed_internal_deps(name) else {
            violations.push(format!(
                "unregistered yuzu crate `{name}`: add it to xtask allowed_internal_deps and docs/architecture/directory-structure.md"
            ));
            continue;
        };

        for dep in &pkg.dependencies {
            if dep.name.starts_with("yuzu_")
                && dep.kind == cargo_metadata::DependencyKind::Normal
                && !allowed.contains(&dep.name.as_str())
            {
                violations.push(format!(
                    "forbidden crate dependency: `{name}` -> `{}` (allowed: {allowed:?})",
                    dep.name
                ));
            }
        }
    }
}

fn check_external_encapsulation(metadata: &cargo_metadata::Metadata, violations: &mut Vec<String>) {
    let encapsulated: &[(&str, &str)] = &[("rowan", "yuzu_syntax"), ("ariadne", "yuzu_cli")];

    for pkg in &metadata.packages {
        let name = pkg.name.as_str();
        if !name.starts_with("yuzu_") {
            continue;
        }
        for dep in &pkg.dependencies {
            for &(ext_crate, owner) in encapsulated {
                if dep.name == ext_crate && name != owner {
                    violations.push(format!(
                        "encapsulation violation: `{name}` directly depends on `{ext_crate}` (only `{owner}` may depend on it)"
                    ));
                }
            }
        }
    }
}

fn check_markdown_links(root: &Path, violations: &mut Vec<String>) -> Result<()> {
    let mut md_files = Vec::new();
    collect_files(
        root,
        &|p| p.extension().and_then(|e| e.to_str()) == Some("md"),
        &mut md_files,
    )?;

    for path in md_files {
        let text = fs::read_to_string(&path)
            .with_context(|| format!("failed to read {}", path.display()))?;
        let Some(parent) = path.parent() else {
            continue;
        };
        for href in extract_markdown_links(&text) {
            if href.starts_with("http://")
                || href.starts_with("https://")
                || href.starts_with('#')
                || href.starts_with("mailto:")
            {
                continue;
            }
            let target_part = href.split('#').next().unwrap_or("");
            if target_part.is_empty() {
                continue;
            }
            let resolved = parent.join(target_part);
            if !resolved.exists() {
                violations.push(format!(
                    "broken markdown link in {}: `{href}`",
                    path.strip_prefix(root).unwrap_or(&path).display()
                ));
            }
        }
    }
    Ok(())
}

fn extract_markdown_links(text: &str) -> Vec<&str> {
    let mut links = Vec::new();
    let mut in_fenced_code = false;

    for line in text.lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("```") {
            in_fenced_code = !in_fenced_code;
            continue;
        }
        if !in_fenced_code {
            let line_bytes = line.as_bytes();
            let mut j = 0;
            while j < line_bytes.len() {
                if line_bytes[j] == b']' && j + 1 < line_bytes.len() && line_bytes[j + 1] == b'(' {
                    let start = j + 2;
                    if let Some(rel_end) = line[start..].find(')') {
                        let href = &line[start..start + rel_end];
                        if !href.is_empty() && !href.contains(char::is_whitespace) {
                            links.push(href);
                        }
                        j = start + rel_end + 1;
                        continue;
                    }
                }
                j += 1;
            }
        }
    }
    links
}

fn check_no_unreviewed_snapshots(root: &Path, violations: &mut Vec<String>) -> Result<()> {
    let mut files = Vec::new();
    collect_files(
        root,
        &|p| {
            p.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.ends_with(".snap.new"))
        },
        &mut files,
    )?;
    for path in files {
        violations.push(format!(
            "unreviewed snapshot file committed: {}",
            path.strip_prefix(root).unwrap_or(&path).display()
        ));
    }
    Ok(())
}

/// Ensure every declared `ErrorCode` is emitted by at least one compiler crate (no dead error codes).
fn check_error_codes_covered(root: &Path, violations: &mut Vec<String>) -> Result<()> {
    let code_rs = root.join("crates/yuzu_diagnostics/src/code.rs");
    let code_src = fs::read_to_string(&code_rs)
        .with_context(|| format!("failed to read {}", code_rs.display()))?;
    let declared = extract_declared_error_codes(&code_src);
    if declared.is_empty() {
        violations.push(
            "failed to extract any ErrorCode variants from crates/yuzu_diagnostics/src/code.rs"
                .to_owned(),
        );
        return Ok(());
    }

    let mut emitter_files = Vec::new();
    collect_files(
        &root.join("crates"),
        &|p| {
            p.extension().and_then(|e| e.to_str()) == Some("rs")
                && !p.starts_with(root.join("crates/yuzu_diagnostics"))
                && !p.starts_with(root.join("crates/yuzu_test_harness"))
                && !p.components().any(|c| c.as_os_str() == "tests")
        },
        &mut emitter_files,
    )?;

    let mut emitted = BTreeSet::new();
    for path in emitter_files {
        let text = fs::read_to_string(&path)
            .with_context(|| format!("failed to read {}", path.display()))?;
        let code_body = text.split("#[cfg(test)]").next().unwrap_or(&text);
        for line in code_body.lines() {
            let code_only = line.split("//").next().unwrap_or("");
            if !code_only.contains("ErrorCode::") {
                continue;
            }
            for code in &declared {
                let needle = format!("ErrorCode::{code}");
                if code_only.contains(&needle) {
                    emitted.insert(code.clone());
                }
            }
        }
    }

    for code in &declared {
        if !emitted.contains(code) {
            violations.push(format!(
                "dead ErrorCode::{code}: declared in yuzu_diagnostics/src/code.rs but never emitted by any compiler crate"
            ));
        }
    }
    Ok(())
}

fn extract_declared_error_codes(src: &str) -> Vec<String> {
    let mut codes = Vec::new();
    for line in src.lines() {
        let trimmed = line.trim_start();
        if let Some((ident, _)) = trimmed.split_once("=> (\"") {
            let ident = ident.trim();
            if ident.len() == 5
                && (ident.starts_with('E') || ident.starts_with('W'))
                && ident[1..].bytes().all(|b| b.is_ascii_digit())
            {
                codes.push(ident.to_owned());
            }
        }
    }
    codes
}

fn collect_files<F>(dir: &Path, predicate: &F, out: &mut Vec<PathBuf>) -> Result<()>
where
    F: Fn(&Path) -> bool,
{
    for entry in fs::read_dir(dir).with_context(|| format!("read_dir {}", dir.display()))? {
        let entry = entry?;
        let path = entry.path();
        let name = entry.file_name();
        if matches!(
            name.to_str(),
            Some(".git" | "target" | "dist" | "node_modules")
        ) {
            continue;
        }
        if path.is_dir() {
            collect_files(&path, predicate, out)?;
        } else if predicate(&path) {
            out.push(path);
        }
    }
    Ok(())
}
