//! Development and CI fitness-function runner (`cargo xtask <cmd>`).
//!
//! Enforces architectural invariants defined in `docs/architecture/directory-structure.md`
//! and `docs/contributing/ai-guardrails.md`.

#![forbid(unsafe_code)]
#![allow(clippy::print_stdout, clippy::print_stderr)]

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

    if !violations.is_empty() {
        eprintln!("arch-check FAILED with {} violation(s):", violations.len());
        for v in &violations {
            eprintln!("  - {v}");
        }
        bail!("architecture fitness check failed");
    }

    println!("arch-check PASSED (crate DAG, external encapsulation, markdown links, snapshots)");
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
        "yuzu_test_harness" => Some(&["yuzu_base", "yuzu_diagnostics", "yuzu_driver"]),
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
    let encapsulated: &[(&str, &str)] = &[
        ("rowan", "yuzu_syntax"),
        ("ariadne", "yuzu_cli"),
        ("rayon", "yuzu_driver"),
    ];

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
    collect_files_with_ext(root, "md", &mut md_files)?;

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
    let bytes = text.as_bytes();
    let mut i = 0;
    let mut in_fenced_code = false;

    for line in text.lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("```") {
            in_fenced_code = !in_fenced_code;
            i += line.len() + 1;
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
        i += line.len() + 1;
        let _ = (i, bytes);
    }
    links
}

fn check_no_unreviewed_snapshots(root: &Path, violations: &mut Vec<String>) -> Result<()> {
    let mut files = Vec::new();
    collect_files_with_suffix(root, ".snap.new", &mut files)?;
    for path in files {
        violations.push(format!(
            "unreviewed snapshot file committed: {}",
            path.strip_prefix(root).unwrap_or(&path).display()
        ));
    }
    Ok(())
}

fn collect_files_with_ext(dir: &Path, ext: &str, out: &mut Vec<PathBuf>) -> Result<()> {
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
            collect_files_with_ext(&path, ext, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some(ext) {
            out.push(path);
        }
    }
    Ok(())
}

fn collect_files_with_suffix(dir: &Path, suffix: &str, out: &mut Vec<PathBuf>) -> Result<()> {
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
            collect_files_with_suffix(&path, suffix, out)?;
        } else if path
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.ends_with(suffix))
        {
            out.push(path);
        }
    }
    Ok(())
}
