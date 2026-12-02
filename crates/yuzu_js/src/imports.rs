//! ES Module import tracking and transitive `_std/*.mjs` runtime dependency closure.

use yuzu_base::{FxIndexMap, FxIndexSet, fx_index_map, fx_index_set};
use yuzu_std::{StdBuiltinFn, StdRuntimeFile};

use crate::ast::{JsImport, JsImportKind};
use crate::hygiene::sanitize_ident;

/// Accumulates `_std/*.mjs` runtime helper imports, cross-file named imports, and namespace
/// imports while emitting a single ES module.
#[derive(Clone, Debug, Default)]
pub(crate) struct ImportTable {
    std_imports: FxIndexMap<StdRuntimeFile, FxIndexSet<String>>,
    /// `import_from` -> (`exported_name` -> `local_alias`)
    named_imports: FxIndexMap<String, FxIndexMap<String, String>>,
    /// `import_from` -> `namespace_alias`
    ns_imports: FxIndexMap<String, String>,
    import_counter: u32,
}

impl ImportTable {
    #[must_use]
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn use_runtime(&mut self, symbol: &str) {
        self.use_std(StdRuntimeFile::Runtime, symbol);
    }

    pub(crate) fn use_builtin(&mut self, builtin: StdBuiltinFn) -> String {
        let sym = builtin.js_export_name().to_owned();
        self.use_std(builtin.runtime_file(), &sym);
        sym
    }

    fn use_std(&mut self, file: StdRuntimeFile, symbol: &str) {
        self.std_imports
            .entry(file)
            .or_insert_with(fx_index_set)
            .insert(symbol.to_owned());
    }

    pub(crate) fn ensure_named_import(&mut self, from: &str, exported: &str) -> String {
        let entry = self
            .named_imports
            .entry(from.to_owned())
            .or_insert_with(fx_index_map);
        if let Some(existing) = entry.get(exported) {
            return existing.clone();
        }
        let alias = format!("$imp_{}_{}", self.import_counter, sanitize_ident(exported));
        self.import_counter += 1;
        entry.insert(exported.to_owned(), alias.clone());
        alias
    }

    pub(crate) fn ensure_ns_import(&mut self, from: &str) -> String {
        if let Some(existing) = self.ns_imports.get(from) {
            return existing.clone();
        }
        let alias = format!("$imp_ns_{}", self.import_counter);
        self.import_counter += 1;
        self.ns_imports.insert(from.to_owned(), alias.clone());
        alias
    }

    pub(crate) fn fresh_reexp_tmp(&mut self) -> String {
        let tmp = format!("$imp_reexp_{}", self.import_counter);
        self.import_counter += 1;
        tmp
    }

    /// Compute the full transitive set of [`StdRuntimeFile`]s required by this module using
    /// [`StdRuntimeFile::deps`], ordered canonically by [`StdRuntimeFile::all`].
    #[must_use]
    pub(crate) fn needed_runtime_files(&self) -> FxIndexSet<StdRuntimeFile> {
        let mut raw = fx_index_set();
        let mut stack: Vec<StdRuntimeFile> = self.std_imports.keys().copied().collect();
        while let Some(file) = stack.pop() {
            if raw.insert(file) {
                for &dep in file.deps() {
                    if !raw.contains(&dep) {
                        stack.push(dep);
                    }
                }
            }
        }
        let mut ordered = fx_index_set();
        for &file in StdRuntimeFile::all() {
            if raw.contains(&file) {
                ordered.insert(file);
            }
        }
        ordered
    }

    /// Build deterministic [`JsImport`] declarations (`_std/*`, namespace imports, named imports).
    #[must_use]
    pub(crate) fn into_js_imports(self, std_import_prefix: &str) -> Vec<JsImport> {
        let mut imports = Vec::new();
        for &file in StdRuntimeFile::all() {
            if let Some(syms) = self.std_imports.get(&file)
                && !syms.is_empty()
            {
                imports.push(JsImport {
                    kind: JsImportKind::Named(
                        syms.iter().map(|s| (s.clone(), s.clone())).collect(),
                    ),
                    from: format!("{std_import_prefix}{}", file.file_name()),
                });
            }
        }
        for (spec, alias) in self.ns_imports {
            imports.push(JsImport {
                kind: JsImportKind::Namespace(alias),
                from: spec,
            });
        }
        for (spec, pairs) in self.named_imports {
            let specs: Vec<(String, String)> = pairs.into_iter().collect();
            imports.push(JsImport {
                kind: JsImportKind::Named(specs),
                from: spec,
            });
        }
        imports
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn async_only_builtin_pulls_runtime_via_deps_closure() {
        let mut table = ImportTable::new();
        assert_eq!(table.use_builtin(StdBuiltinFn::AsyncAll), "$yuzu_Async_all");
        let needed = table.needed_runtime_files();
        assert!(needed.contains(&StdRuntimeFile::Async));
        assert!(needed.contains(&StdRuntimeFile::Runtime));
        assert!(!needed.contains(&StdRuntimeFile::Core));
        assert!(!needed.contains(&StdRuntimeFile::Json));

        let js_imports = table.into_js_imports("./_std/");
        assert_eq!(js_imports.len(), 1);
        assert_eq!(js_imports[0].from, "./_std/async.mjs");
    }

    #[test]
    fn json_only_builtin_pulls_runtime_and_deduplicates_named_imports() {
        let mut table = ImportTable::new();
        table.use_builtin(StdBuiltinFn::JsonParseRaw);
        let a1 = table.ensure_named_import("./helper.mjs", "foo");
        let a2 = table.ensure_named_import("./helper.mjs", "foo");
        assert_eq!(a1, a2);
        let needed = table.needed_runtime_files();
        assert!(needed.contains(&StdRuntimeFile::Json));
        assert!(needed.contains(&StdRuntimeFile::Runtime));
    }
}
