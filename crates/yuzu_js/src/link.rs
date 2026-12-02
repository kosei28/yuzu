//! Multi-file ES Module linking over [`TirProject`]: export access tables, cross-file
//! specialized private-helper exports, and relative POSIX import specifiers.

use std::path::{Component, Path, PathBuf};

use yuzu_base::{FileId, FxIndexMap, FxIndexSet, Interner, fx_index_map, fx_index_set};
use yuzu_hir::Visibility;
use yuzu_ty::{
    DefId, EffectAbi, ScopeOwner, TirExpr, TirExprKind, TirItem, TirMod, TirModule, TirProject,
    TirVisitor, walk_expr, walk_item,
};

use crate::extern_abi::{extern_returns_task, fn_returns_task};
use crate::lower::{EmitContext, ExternalDefAccess};
use crate::naming::{STD_OUT_DIR_NAME, async_internal_export_name, private_export_name};

/// Precomputed per-file [`EmitContext`]s for emitting every module in a [`TirProject`].
#[derive(Clone, Debug)]
pub struct ProjectLinkPlan {
    pub contexts: FxIndexMap<FileId, EmitContext>,
}

/// Build cross-file ES Module link contexts for `project` without mutating any [`TirModule`].
#[must_use]
pub fn plan_project_links(
    project: &mut TirProject,
    interner: &Interner,
    out_rel_paths: &FxIndexMap<FileId, PathBuf>,
) -> ProjectLinkPlan {
    // Pass 1: identify every async / Task-returning function and its JS arity across the project.
    let mut async_task_defs: FxIndexMap<DefId, usize> = fx_index_map();
    for tir_mod in project.modules.values() {
        collect_async_task_defs(&tir_mod.items, &mut project.tys, &mut async_task_defs);
    }

    // Pass 2: index definition ownership, value defs, and inline mods immutably.
    let mut def_owner_file: FxIndexMap<DefId, FileId> = fx_index_map();
    let mut value_defs: FxIndexSet<DefId> = fx_index_set();
    let mut mods_by_def: FxIndexMap<DefId, (FileId, &TirMod)> = fx_index_map();
    for (&file_id, tir_mod) in &project.modules {
        index_module_defs(
            file_id,
            &tir_mod.items,
            &mut def_owner_file,
            &mut value_defs,
            &mut mods_by_def,
        );
    }

    // Pass 3: build canonical export access table (`DefId -> (owner_file, root_export, chain)`).
    let mut export_table: FxIndexMap<DefId, (FileId, String, Vec<String>)> = fx_index_map();
    for &file_id in &project.order {
        let Some(tir_mod) = project.modules.get(&file_id) else {
            continue;
        };
        for item in &tir_mod.items {
            match item {
                TirItem::Fn(f) if f.visibility == Visibility::Public => {
                    let root_name = if async_task_defs.contains_key(&f.def_id) {
                        async_internal_export_name(f.def_id)
                    } else {
                        interner.resolve(f.name).to_owned()
                    };
                    export_table
                        .entry(f.def_id)
                        .or_insert_with(|| (file_id, root_name, Vec::new()));
                }
                TirItem::Const(c) if c.visibility == Visibility::Public => {
                    let root_name = interner.resolve(c.name).to_owned();
                    export_table
                        .entry(c.def_id)
                        .or_insert_with(|| (file_id, root_name, Vec::new()));
                }
                TirItem::ExternBlock(eb) => {
                    for ef in &eb.fns {
                        if ef.visibility == Visibility::Public {
                            let root_name = if async_task_defs.contains_key(&ef.def_id) {
                                async_internal_export_name(ef.def_id)
                            } else {
                                interner.resolve(ef.name).to_owned()
                            };
                            export_table
                                .entry(ef.def_id)
                                .or_insert_with(|| (file_id, root_name, Vec::new()));
                        }
                    }
                }
                TirItem::Mod(m) if m.visibility == Visibility::Public => {
                    let root_name = interner.resolve(m.name).to_owned();
                    export_table
                        .entry(m.def_id)
                        .or_insert_with(|| (file_id, root_name.clone(), Vec::new()));
                    let mut walker = NestedExportWalker {
                        modules: &project.modules,
                        mods_by_def: &mods_by_def,
                        async_task_defs: &async_task_defs,
                        def_owner_file: &def_owner_file,
                        interner,
                        file_id,
                        root_name: &root_name,
                        chain: Vec::new(),
                        visited: fx_index_set(),
                        table: &mut export_table,
                    };
                    walker.visit(m.def_id);
                }
                _ => {}
            }
        }

        for reexp in &tir_mod.reexports {
            if reexp.owner != ScopeOwner::File(file_id) || reexp.is_namespace {
                continue;
            }
            let exported = interner.resolve(reexp.alias).to_owned();
            // When a file re-exports its own async/Task function at file root (e.g. from a
            // private inline `mod`), cross-file Yuzu callers import `$yuzu_async_<id>` while
            // external JS callers receive the public `export async function <alias>` wrapper.
            let root_name = if async_task_defs.contains_key(&reexp.target)
                && def_owner_file.get(&reexp.target) == Some(&file_id)
            {
                async_internal_export_name(reexp.target)
            } else {
                exported.clone()
            };
            export_table
                .entry(reexp.target)
                .or_insert_with(|| (file_id, root_name, Vec::new()));
            if mods_by_def.contains_key(&reexp.target) {
                let mut walker = NestedExportWalker {
                    modules: &project.modules,
                    mods_by_def: &mods_by_def,
                    async_task_defs: &async_task_defs,
                    def_owner_file: &def_owner_file,
                    interner,
                    file_id,
                    root_name: &exported,
                    chain: Vec::new(),
                    visited: fx_index_set(),
                    table: &mut export_table,
                };
                walker.visit(reexp.target);
            }
        }
    }

    // Pass 4: synthesize `$yuzu_priv_<id>` exports for private helpers referenced by cross-file
    // specialized functions without mutating `TirModule`.
    let mut extra_private_exports: FxIndexMap<FileId, Vec<(DefId, String)>> = fx_index_map();
    for (&cur_file, tir_mod) in &project.modules {
        let mut collector = DefRefCollector { refs: Vec::new() };
        for item in &tir_mod.items {
            collector.visit_item(item);
        }
        for stmt in &tir_mod.top_level_stmts {
            collector.visit_stmt(stmt);
        }
        for def_id in collector.refs {
            if export_table.contains_key(&def_id) || !value_defs.contains(&def_id) {
                continue;
            }
            if let Some(&owner_file) = def_owner_file.get(&def_id)
                && owner_file != cur_file
            {
                let alias = private_export_name(def_id);
                extra_private_exports
                    .entry(owner_file)
                    .or_default()
                    .push((def_id, alias.clone()));
                export_table.insert(def_id, (owner_file, alias, Vec::new()));
            }
        }
    }

    // Pass 5: assemble one `EmitContext` per module.
    let mut contexts = fx_index_map();
    for &file_id in &project.order {
        let Some(cur_rel) = out_rel_paths.get(&file_id) else {
            continue;
        };
        let mut ctx = build_emit_context(file_id, cur_rel, out_rel_paths, &export_table);
        ctx.external_async_defs = async_task_defs.clone();
        if let Some(privs) = extra_private_exports.shift_remove(&file_id) {
            ctx.extra_private_exports = privs;
        }
        contexts.insert(file_id, ctx);
    }

    ProjectLinkPlan { contexts }
}

pub(crate) fn collect_async_task_defs(
    items: &[TirItem],
    tys: &mut yuzu_ty::TyInterner,
    out: &mut FxIndexMap<DefId, usize>,
) {
    for item in items {
        match item {
            TirItem::Mod(m) => collect_async_task_defs(&m.items, tys, out),
            TirItem::Fn(f) if f.is_async || fn_returns_task(f, tys) => {
                let arity = f.params.len() + usize::from(f.abi == EffectAbi::WithCtx);
                out.insert(f.def_id, arity);
            }
            TirItem::ExternBlock(eb) => {
                for ef in &eb.fns {
                    if ef.is_async || extern_returns_task(ef, tys) {
                        let arity = ef.params.len() + usize::from(ef.abi == EffectAbi::WithCtx);
                        out.insert(ef.def_id, arity);
                    }
                }
            }
            _ => {}
        }
    }
}

fn index_module_defs<'a>(
    file_id: FileId,
    items: &'a [TirItem],
    def_owner_file: &mut FxIndexMap<DefId, FileId>,
    value_defs: &mut FxIndexSet<DefId>,
    mods_by_def: &mut FxIndexMap<DefId, (FileId, &'a TirMod)>,
) {
    for item in items {
        match item {
            TirItem::Mod(m) => {
                def_owner_file.insert(m.def_id, file_id);
                mods_by_def.insert(m.def_id, (file_id, m));
                index_module_defs(file_id, &m.items, def_owner_file, value_defs, mods_by_def);
            }
            TirItem::Fn(f) => {
                def_owner_file.insert(f.def_id, file_id);
                value_defs.insert(f.def_id);
            }
            TirItem::Const(c) => {
                def_owner_file.insert(c.def_id, file_id);
                value_defs.insert(c.def_id);
            }
            TirItem::ExternBlock(eb) => {
                for ef in &eb.fns {
                    def_owner_file.insert(ef.def_id, file_id);
                    value_defs.insert(ef.def_id);
                }
            }
        }
    }
}

struct NestedExportWalker<'a> {
    modules: &'a FxIndexMap<FileId, TirModule>,
    mods_by_def: &'a FxIndexMap<DefId, (FileId, &'a TirMod)>,
    async_task_defs: &'a FxIndexMap<DefId, usize>,
    def_owner_file: &'a FxIndexMap<DefId, FileId>,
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
        let Some(&(mod_file, tir_mod_item)) = self.mods_by_def.get(&mod_def) else {
            return;
        };

        for item in &tir_mod_item.items {
            match item {
                TirItem::Fn(f) if f.visibility == Visibility::Public => {
                    self.record_member(f.def_id, self.interner.resolve(f.name), false);
                }
                TirItem::Const(c) if c.visibility == Visibility::Public => {
                    self.record_member(c.def_id, self.interner.resolve(c.name), false);
                }
                TirItem::ExternBlock(eb) => {
                    for ef in &eb.fns {
                        if ef.visibility == Visibility::Public {
                            self.record_member(ef.def_id, self.interner.resolve(ef.name), false);
                        }
                    }
                }
                TirItem::Mod(sub_m) if sub_m.visibility == Visibility::Public => {
                    self.record_member(sub_m.def_id, self.interner.resolve(sub_m.name), true);
                }
                _ => {}
            }
        }

        if let Some(owner_mod) = self.modules.get(&mod_file) {
            for reexp in &owner_mod.reexports {
                if reexp.owner != ScopeOwner::InlineMod(mod_def) || reexp.is_namespace {
                    continue;
                }
                let is_mod = self.mods_by_def.contains_key(&reexp.target);
                self.record_member(reexp.target, self.interner.resolve(reexp.alias), is_mod);
            }
        }
    }

    fn record_member(&mut self, def_id: DefId, name: &str, is_mod: bool) {
        if !is_mod
            && self.async_task_defs.contains_key(&def_id)
            && self.def_owner_file.get(&def_id) == Some(&self.file_id)
        {
            self.table
                .entry(def_id)
                .or_insert_with(|| (self.file_id, async_internal_export_name(def_id), Vec::new()));
            return;
        }
        self.chain.push(name.to_owned());
        self.table
            .entry(def_id)
            .or_insert_with(|| (self.file_id, self.root_name.to_owned(), self.chain.clone()));
        if is_mod {
            self.visit(def_id);
        }
        self.chain.pop();
    }
}

struct DefRefCollector {
    refs: Vec<DefId>,
}

impl TirVisitor for DefRefCollector {
    fn visit_item(&mut self, item: &TirItem) {
        walk_item(self, item);
    }

    fn visit_expr(&mut self, expr: &TirExpr) {
        if let TirExprKind::DefRef(d) = expr.kind {
            self.refs.push(d);
        }
        walk_expr(self, expr);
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
        format!("./{STD_OUT_DIR_NAME}/")
    } else {
        format!("{}{STD_OUT_DIR_NAME}/", "../".repeat(depth))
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
        external_async_defs: fx_index_map(),
        extra_private_exports: Vec::new(),
    }
}

/// Compute a relative POSIX ESM import specifier from `from_file` to `to_file`.
#[must_use]
pub fn relative_posix_path(from_file: &Path, to_file: &Path) -> String {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn relative_posix_path_handles_sibling_nested_and_parent_dirs() {
        assert_eq!(
            relative_posix_path(Path::new("main.mjs"), Path::new("helper.mjs")),
            "./helper.mjs"
        );
        assert_eq!(
            relative_posix_path(Path::new("a/b/main.mjs"), Path::new("a/c/util.mjs")),
            "../c/util.mjs"
        );
        assert_eq!(
            relative_posix_path(Path::new("a/b/main.mjs"), Path::new("root.mjs")),
            "../../root.mjs"
        );
    }
}
