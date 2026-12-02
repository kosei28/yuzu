//! Module specifier classification and deterministic file-level import DAG topological sort.

use yuzu_base::{FileId, FxIndexMap, Span, fx_index_map};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_std::StdModule;

/// Classified `from "<specifier>"` module import specifier (Spec §6.3).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum SpecifierKind<'a> {
    /// Relative path `./*.yuzu` or `../*.yuzu`.
    Relative(&'a str),
    /// Project `srcDir`-rooted path `#/*.yuzu` (prefix `#/` stripped).
    Rooted(&'a str),
    /// Built-in standard library module `std:*` (prefix `std:` stripped).
    Std(&'a str),
    /// External JavaScript package `npm:*` (prefix `npm:` stripped).
    Npm(&'a str),
    /// Malformed or unsupported specifier (missing `.yuzu` extension, bare path, etc.).
    Invalid,
}

/// Classify a raw `from "..."` specifier string according to Spec §6.3.
#[must_use]
pub fn classify_specifier(spec: &str) -> SpecifierKind<'_> {
    if let Some(rest) = spec.strip_prefix("std:") {
        if rest.is_empty() {
            SpecifierKind::Invalid
        } else {
            SpecifierKind::Std(rest)
        }
    } else if let Some(rest) = spec.strip_prefix("npm:") {
        if rest.is_empty() {
            SpecifierKind::Invalid
        } else {
            SpecifierKind::Npm(rest)
        }
    } else if let Some(rest) = spec.strip_prefix("#/") {
        if has_nonempty_stem_with_ext(rest, &[".yuzu"])
            && !rest.split('/').any(|seg| seg == ".." || seg.is_empty())
        {
            SpecifierKind::Rooted(rest)
        } else {
            SpecifierKind::Invalid
        }
    } else if is_valid_relative_path_with_ext(spec, &[".yuzu"]) {
        SpecifierKind::Relative(spec)
    } else {
        SpecifierKind::Invalid
    }
}

fn has_nonempty_stem_with_ext(path: &str, exts: &[&str]) -> bool {
    if path.is_empty() || path.split('/').any(str::is_empty) {
        return false;
    }
    let Some(file_name) = path.rsplit('/').next() else {
        return false;
    };
    exts.iter()
        .any(|ext| file_name.len() > ext.len() && file_name.ends_with(ext))
}

fn is_valid_relative_path_with_ext(spec: &str, exts: &[&str]) -> bool {
    let Some(rest) = spec.strip_prefix("./").or_else(|| spec.strip_prefix("../")) else {
        return false;
    };
    has_nonempty_stem_with_ext(rest, exts)
}

/// Check whether a `std:<name>` module name exists in the compiler's standard library.
#[must_use]
pub fn is_known_std_module(name: &str) -> bool {
    StdModule::from_name(name).is_some()
}

/// Check whether a `from "..." extern { ... }` specifier is a valid `npm:<pkg>` or relative `.mjs`/`.js` path.
#[must_use]
pub fn is_valid_extern_specifier(spec: &str) -> bool {
    matches!(classify_specifier(spec), SpecifierKind::Npm(_))
        || is_valid_relative_path_with_ext(spec, &[".mjs", ".js"])
}

/// Directed file import edge `from_file -> to_file` with the `from` specifier span.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct ImportEdge {
    pub from: FileId,
    pub to: FileId,
    pub span: Span,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum VisitState {
    White,
    Gray,
    Black,
}

/// Topologically sort files (dependencies before dependents) and detect cycles (`E0201`).
#[must_use]
pub fn topo_sort_files(
    files: &[FileId],
    edges: &[ImportEdge],
    file_names: &FxIndexMap<FileId, String>,
) -> (Vec<FileId>, Vec<Diagnostic>) {
    let mut adj: FxIndexMap<FileId, Vec<(FileId, Span)>> = fx_index_map();
    for &f in files {
        adj.entry(f).or_default();
    }
    for e in edges {
        adj.entry(e.from).or_default().push((e.to, e.span));
    }

    let mut state: FxIndexMap<FileId, VisitState> = fx_index_map();
    for &f in files {
        state.insert(f, VisitState::White);
    }

    let mut order = Vec::with_capacity(files.len());
    let mut diagnostics = Vec::new();
    let mut stack: Vec<(FileId, Option<Span>)> = Vec::new();

    for &f in files {
        if state.get(&f).copied() == Some(VisitState::White) {
            dfs(
                f,
                &adj,
                file_names,
                &mut state,
                &mut stack,
                &mut order,
                &mut diagnostics,
            );
        }
    }

    (order, diagnostics)
}

fn dfs(
    node: FileId,
    adj: &FxIndexMap<FileId, Vec<(FileId, Span)>>,
    file_names: &FxIndexMap<FileId, String>,
    state: &mut FxIndexMap<FileId, VisitState>,
    stack: &mut Vec<(FileId, Option<Span>)>,
    order: &mut Vec<FileId>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    state.insert(node, VisitState::Gray);
    stack.push((node, None));

    if let Some(neighbors) = adj.get(&node) {
        for &(next, edge_span) in neighbors {
            if let Some(last) = stack.last_mut() {
                last.1 = Some(edge_span);
            }
            match state.get(&next).copied().unwrap_or(VisitState::White) {
                VisitState::White => {
                    dfs(next, adj, file_names, state, stack, order, diagnostics);
                }
                VisitState::Gray => {
                    let start_idx = stack.iter().position(|(id, _)| *id == next).unwrap_or(0);
                    let cycle_frames = &stack[start_idx..];
                    let mut chain_names: Vec<String> = cycle_frames
                        .iter()
                        .map(|(id, _)| {
                            file_names
                                .get(id)
                                .cloned()
                                .unwrap_or_else(|| format!("file#{}", id.raw()))
                        })
                        .collect();
                    chain_names.push(
                        file_names
                            .get(&next)
                            .cloned()
                            .unwrap_or_else(|| format!("file#{}", next.raw())),
                    );
                    let mut diag = Diagnostic::error(
                        ErrorCode::E0201,
                        format!(
                            "circular file import detected: {}",
                            chain_names.join(" -> ")
                        ),
                    )
                    .with_primary_label(edge_span, "import closes cycle here");

                    for &(frame_file, frame_edge) in
                        &cycle_frames[..cycle_frames.len().saturating_sub(1)]
                    {
                        if let Some(sp) = frame_edge {
                            let fname = file_names
                                .get(&frame_file)
                                .cloned()
                                .unwrap_or_else(|| format!("file#{}", frame_file.raw()));
                            diag = diag.with_secondary_label(
                                sp,
                                format!("cycle passes through `{fname}`"),
                            );
                        }
                    }
                    diagnostics.push(diag);
                }
                VisitState::Black => {}
            }
        }
    }

    stack.pop();
    state.insert(node, VisitState::Black);
    order.push(node);
}

#[cfg(test)]
mod tests {
    use yuzu_base::{TextRange, TextSize};

    use super::*;

    #[test]
    fn classifies_all_specifier_forms() {
        assert_eq!(
            classify_specifier("./email.yuzu"),
            SpecifierKind::Relative("./email.yuzu")
        );
        assert_eq!(
            classify_specifier("../ids.yuzu"),
            SpecifierKind::Relative("../ids.yuzu")
        );
        assert_eq!(
            classify_specifier("#/domain/order.yuzu"),
            SpecifierKind::Rooted("domain/order.yuzu")
        );
        assert_eq!(classify_specifier("std:json"), SpecifierKind::Std("json"));
        assert_eq!(classify_specifier("npm:pg"), SpecifierKind::Npm("pg"));
        assert_eq!(classify_specifier("./missing_ext"), SpecifierKind::Invalid);
        assert_eq!(classify_specifier("bare"), SpecifierKind::Invalid);

        assert!(is_known_std_module("json"));
        assert!(!is_known_std_module("nonexistent"));
        assert!(is_valid_extern_specifier("npm:pg"));
        assert!(is_valid_extern_specifier("./helper.mjs"));
        assert!(is_valid_extern_specifier("../helper.js"));
        assert!(!is_valid_extern_specifier("./helper.yuzu"));
    }

    #[test]
    fn topo_sort_detects_cycle_and_orders_dag() {
        let f0 = FileId::new(0);
        let f1 = FileId::new(1);
        let sp0 = Span::new(f0, TextRange::new(TextSize::from(0), TextSize::from(5)));
        let sp1 = Span::new(f1, TextRange::new(TextSize::from(0), TextSize::from(5)));
        let mut names = fx_index_map();
        names.insert(f0, "a.yuzu".to_owned());
        names.insert(f1, "b.yuzu".to_owned());

        let (order, diags) = topo_sort_files(
            &[f0, f1],
            &[ImportEdge {
                from: f0,
                to: f1,
                span: sp0,
            }],
            &names,
        );
        assert!(diags.is_empty());
        assert_eq!(order, vec![f1, f0]);

        let (_, cycle_diags) = topo_sort_files(
            &[f0, f1],
            &[
                ImportEdge {
                    from: f0,
                    to: f1,
                    span: sp0,
                },
                ImportEdge {
                    from: f1,
                    to: f0,
                    span: sp1,
                },
            ],
            &names,
        );
        assert_eq!(cycle_diags.len(), 1);
        assert_eq!(cycle_diags[0].code, ErrorCode::E0201);
        assert_eq!(cycle_diags[0].labels.len(), 2);
    }

    #[test]
    fn rejects_stemless_and_empty_segment_specifiers() {
        for invalid in [
            "./.yuzu",
            "../.yuzu",
            "./dir/.yuzu",
            "./a//b.yuzu",
            "#/.yuzu",
            "#/dir/.yuzu",
            "#/a//b.yuzu",
            "#/../a.yuzu",
        ] {
            assert_eq!(
                classify_specifier(invalid),
                SpecifierKind::Invalid,
                "expected invalid specifier for `{invalid}`"
            );
        }
        assert_eq!(
            classify_specifier("./a.yuzu"),
            SpecifierKind::Relative("./a.yuzu")
        );
        assert_eq!(
            classify_specifier("#/dir/a.yuzu"),
            SpecifierKind::Rooted("dir/a.yuzu")
        );

        for invalid_ext in [
            "./.mjs",
            "./.js",
            "../.mjs",
            "../.js",
            "./dir/.mjs",
            "./a//b.mjs",
            "foo.mjs",
            "npm:",
        ] {
            assert!(
                !is_valid_extern_specifier(invalid_ext),
                "expected invalid extern specifier for `{invalid_ext}`"
            );
        }
        for valid_ext in ["./a.mjs", "../b.js", "./dir/c.mjs", "npm:lodash"] {
            assert!(
                is_valid_extern_specifier(valid_ext),
                "expected valid extern specifier for `{valid_ext}`"
            );
        }
    }
}
