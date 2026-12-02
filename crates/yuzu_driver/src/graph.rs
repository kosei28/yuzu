//! Multi-file `.yuzu` import graph discovery, loading, and unified path normalization.

use std::collections::VecDeque;
use std::fs;
use std::path::{Component, Path, PathBuf};

use yuzu_base::{FileId, FxIndexMap, Interner, SourceFile, Span, fx_index_map};
use yuzu_diagnostics::{Diagnostic, DiagnosticSink, ErrorCode};
use yuzu_hir::{ItemKind, ModuleHir, lower_file};
use yuzu_resolve::{ImportEdge, SpecifierKind, classify_specifier};
use yuzu_syntax::parse;

use crate::DriverError;

/// Discovered transitive `.yuzu` module graph rooted at an entry file.
pub(crate) struct ModuleGraph {
    pub(crate) entry_id: FileId,
    path_to_id: FxIndexMap<PathBuf, FileId>,
    pub(crate) id_to_path: FxIndexMap<FileId, PathBuf>,
    pub(crate) files: Vec<SourceFile>,
    pub(crate) hirs: FxIndexMap<FileId, ModuleHir>,
    pub(crate) import_map: FxIndexMap<(FileId, String), FileId>,
    pub(crate) edges: Vec<ImportEdge>,
    pub(crate) file_names: FxIndexMap<FileId, String>,
    pub(crate) interner: Interner,
}

impl ModuleGraph {
    /// Load `canonical_entry` and perform BFS discovery of all transitive local `.yuzu` imports.
    pub(crate) fn discover(
        canonical_entry: &Path,
        src_root: Option<&Path>,
        sink: &mut DiagnosticSink,
    ) -> Result<Self, DriverError> {
        let mut graph = Self {
            entry_id: FileId::new(0),
            path_to_id: fx_index_map(),
            id_to_path: fx_index_map(),
            files: Vec::new(),
            hirs: fx_index_map(),
            import_map: fx_index_map(),
            edges: Vec::new(),
            file_names: fx_index_map(),
            interner: Interner::new(),
        };

        let entry_id = graph.load_file(canonical_entry, sink)?;
        graph.entry_id = entry_id;

        let mut queue = VecDeque::new();
        queue.push_back(entry_id);

        while let Some(cur_id) = queue.pop_front() {
            let cur_path = graph.id_to_path[&cur_id].clone();
            let cur_dir = cur_path
                .parent()
                .map_or_else(|| PathBuf::from("."), Path::to_path_buf);

            let raw_imports = collect_file_imports(&graph.hirs[&cur_id]);
            for (spec, span) in raw_imports {
                let target_path = match classify_specifier(&spec) {
                    SpecifierKind::Relative(rel) => normalize_path(&cur_dir.join(rel)),
                    SpecifierKind::Rooted(rest) => {
                        if let Some(root) = src_root {
                            normalize_path(&root.join(rest))
                        } else {
                            sink.push(
                                Diagnostic::error(
                                    ErrorCode::E0002,
                                    format!(
                                        "cannot resolve `#/{rest}` without a `yuzu.json` manifest"
                                    ),
                                )
                                .with_primary_label(span, "`#/` import requires `yuzu.json`"),
                            );
                            continue;
                        }
                    }
                    SpecifierKind::Std(_) | SpecifierKind::Npm(_) | SpecifierKind::Invalid => {
                        // Validated by `yuzu_resolve` with exact E0204 / E0205 / E0003 diagnostics.
                        continue;
                    }
                };

                let canonical_target = canonicalize_best_effort(&target_path);
                let target_id = if let Some(&existing) = graph.path_to_id.get(&canonical_target) {
                    existing
                } else if canonical_target.is_file() {
                    let tid = graph.load_file(&canonical_target, sink)?;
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

                graph.import_map.insert((cur_id, spec), target_id);
                graph.edges.push(ImportEdge {
                    from: cur_id,
                    to: target_id,
                    span,
                });
            }
        }

        Ok(graph)
    }

    fn load_file(&mut self, path: &Path, sink: &mut DiagnosticSink) -> Result<FileId, DriverError> {
        let source = fs::read_to_string(path).map_err(|source| DriverError::Io {
            path: path.to_path_buf(),
            source,
        })?;
        let id = FileId::new(u32::try_from(self.files.len()).unwrap_or(u32::MAX));
        let display_name = path.display().to_string();
        let sf = SourceFile::new(id, display_name.clone(), source);

        let parsed = parse(id, sf.text());
        sink.extend(parsed.diagnostics().iter().cloned());

        let lowered = lower_file(id, &parsed.syntax(), &mut self.interner);
        sink.extend(lowered.diagnostics);

        self.path_to_id.insert(path.to_path_buf(), id);
        self.id_to_path.insert(id, path.to_path_buf());
        self.file_names.insert(id, display_name);
        self.files.push(sf);
        self.hirs.insert(id, lowered.hir);
        Ok(id)
    }

    pub(crate) fn compute_common_base_dir(&self, src_root: Option<&Path>) -> PathBuf {
        if let Some(root) = src_root
            && self.id_to_path.values().all(|p| p.starts_with(root))
        {
            return root.to_path_buf();
        }
        let mut dirs = self
            .id_to_path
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

pub(crate) fn canonicalize_best_effort(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| normalize_path(path))
}

/// Lexically collapse `.` and `..` components on an arbitrary path.
pub(crate) fn normalize_path(path: &Path) -> PathBuf {
    normalize_components(path, true).unwrap_or_else(|| path.to_path_buf())
}

/// Lexically normalize a relative path guaranteed not to escape above root (returns `None` on
/// leading `..`, absolute root, or Windows prefix).
pub(crate) fn normalize_rel_under_root(rel: &Path) -> Option<PathBuf> {
    normalize_components(rel, false)
}

fn normalize_components(path: &Path, allow_absolute_and_escape: bool) -> Option<PathBuf> {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => match out.components().next_back() {
                Some(Component::Normal(_)) => {
                    out.pop();
                }
                Some(Component::RootDir | Component::Prefix(_)) => {
                    if !allow_absolute_and_escape {
                        return None;
                    }
                }
                None | Some(Component::ParentDir | Component::CurDir) => {
                    if !allow_absolute_and_escape {
                        return None;
                    }
                    out.push(Component::ParentDir);
                }
            },
            Component::Normal(s) => out.push(s),
            other @ (Component::RootDir | Component::Prefix(_)) => {
                if !allow_absolute_and_escape {
                    return None;
                }
                out.push(other);
            }
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalize_path_preserves_leading_parent_dirs_and_rel_under_root_rejects_escapes() {
        assert_eq!(
            normalize_path(Path::new("../a.yuzu")),
            PathBuf::from("../a.yuzu")
        );
        assert_eq!(
            normalize_path(Path::new("../../a.yuzu")),
            PathBuf::from("../../a.yuzu")
        );
        assert_eq!(
            normalize_path(Path::new("../dir/../a.yuzu")),
            PathBuf::from("../a.yuzu")
        );
        assert_eq!(
            normalize_path(Path::new("/a/b/../c.yuzu")),
            PathBuf::from("/a/c.yuzu")
        );
        assert_eq!(
            normalize_path(Path::new("/../c.yuzu")),
            PathBuf::from("/c.yuzu")
        );

        assert_eq!(normalize_rel_under_root(Path::new("../a.yuzu")), None);
        assert_eq!(
            normalize_rel_under_root(Path::new("sub/../../a.yuzu")),
            None
        );
        assert_eq!(normalize_rel_under_root(Path::new("/a.yuzu")), None);
        assert_eq!(
            normalize_rel_under_root(Path::new("sub/../a.yuzu")),
            Some(PathBuf::from("a.yuzu"))
        );
    }
}
