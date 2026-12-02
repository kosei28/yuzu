//! Pass 1 (item & type-parameter collection) and Pass 2 (external + fixed-point local `use` resolution).

use yuzu_base::{FileId, FxIndexMap, FxIndexSet, Span, Symbol, fx_index_map, fx_index_set, ice};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::{ItemId, ItemKind, TypeParam, Visibility};
use yuzu_std::{StdBuiltinFn, StdBuiltinType, StdModule};

use crate::FileResolver;
use crate::def::{
    DefId, DefInfo, DefKind, DefName, Reexport, ScopeOwner, TypeParamId, TypeParamInfo,
};
use crate::graph::{SpecifierKind, classify_specifier, is_valid_extern_specifier};
use crate::scope::{ScopeEntry, ScopeTarget};

impl FileResolver<'_> {
    pub(crate) fn with_inline_mod_scope<R>(
        &mut self,
        mod_def: DefId,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        self.scope_stack.push(ScopeOwner::InlineMod(mod_def));
        let out = f(self);
        self.scope_stack.pop();
        out
    }

    fn alloc_def(
        &mut self,
        kind: DefKind,
        name: Symbol,
        item_id: ItemId,
        visibility: Visibility,
        owner: ScopeOwner,
    ) -> DefId {
        let raw = u32::try_from(self.state.defs.len()).unwrap_or_else(|_| {
            ice!("definition table overflow");
        });
        let id = DefId(raw);
        let span = self.hir.source_map.item_span(item_id);
        self.state.defs.push(DefInfo {
            id,
            file: self.hir.file,
            kind,
            name: DefName::Named(name),
            item_id: Some(item_id),
            visibility,
            owner,
            span,
        });
        self.item_defs.insert(item_id, id);

        let entry = ScopeEntry {
            target: ScopeTarget::Def(kind, id),
            visibility,
            span,
        };
        if let Err(prev_span) = self.state.scopes.insert(owner, name, entry) {
            self.emit_duplicate_def(name, span, prev_span);
        }
        id
    }

    fn emit_duplicate_def(&mut self, name: Symbol, span: Span, prev_span: Span) {
        self.state.diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0202,
                format!(
                    "duplicate definition `{}` in module",
                    self.interner.resolve(name)
                ),
            )
            .with_primary_label(span, "redefined here")
            .with_secondary_label(prev_span, "first defined here"),
        );
    }

    fn emit_duplicate_binding(&mut self, alias: Symbol, span: Span, prev_span: Span) {
        self.state.diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0202,
                format!(
                    "duplicate binding `{}` in module scope",
                    self.interner.resolve(alias)
                ),
            )
            .with_primary_label(span, "re-imported here")
            .with_secondary_label(prev_span, "first defined here"),
        );
    }

    fn alloc_type_params(&mut self, def_id: DefId, params: &[TypeParam]) {
        if params.is_empty() {
            return;
        }
        let mut ids = Vec::with_capacity(params.len());
        let mut seen: FxIndexMap<Symbol, Span> = fx_index_map();
        for tp in params {
            let span = Span::new(self.hir.file, tp.range);
            if let Some(&prev_span) = seen.get(&tp.name) {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0202,
                        format!(
                            "duplicate type parameter `{}`",
                            self.interner.resolve(tp.name)
                        ),
                    )
                    .with_primary_label(span, "redeclared here")
                    .with_secondary_label(prev_span, "first declared here"),
                );
            } else {
                seen.insert(tp.name, span);
            }
            let raw = u32::try_from(self.state.type_params.len()).unwrap_or_else(|_| {
                ice!("type parameter table overflow");
            });
            let tp_id = TypeParamId(raw);
            self.state.type_params.push(TypeParamInfo {
                id: tp_id,
                name: tp.name,
                kind: tp.kind,
                span,
            });
            ids.push(tp_id);
        }
        self.state.item_type_params.insert(def_id, ids);
    }

    pub(crate) fn collect_items(&mut self, items: &[ItemId], owner: ScopeOwner) {
        self.state.scopes.ensure_scope(owner);
        for &item_id in items {
            let item = &self.hir.items[item_id];
            match &item.kind {
                ItemKind::Mod(m) => {
                    if let Some(name) = m.name {
                        let mod_def =
                            self.alloc_def(DefKind::Mod, name, item_id, item.visibility, owner);
                        self.collect_items(&m.items, ScopeOwner::InlineMod(mod_def));
                    }
                }
                ItemKind::Fn(f) => {
                    if let Some(name) = f.name {
                        let def_id =
                            self.alloc_def(DefKind::Fn, name, item_id, item.visibility, owner);
                        self.alloc_type_params(def_id, &f.sig.type_params);
                    }
                }
                ItemKind::Const(c) => {
                    if let Some(name) = c.name {
                        self.alloc_def(DefKind::Const, name, item_id, item.visibility, owner);
                    }
                }
                ItemKind::TypeAlias(t) => {
                    if let Some(name) = t.name {
                        let def_id = self.alloc_def(
                            DefKind::TypeAlias,
                            name,
                            item_id,
                            item.visibility,
                            owner,
                        );
                        self.alloc_type_params(def_id, &t.type_params);
                    }
                }
                ItemKind::OpaqueType(o) => {
                    if let Some(name) = o.name {
                        let def_id = self.alloc_def(
                            DefKind::OpaqueType,
                            name,
                            item_id,
                            item.visibility,
                            owner,
                        );
                        self.alloc_type_params(def_id, &o.type_params);
                    }
                }
                ItemKind::ExternType(e) => {
                    if let Some(name) = e.name {
                        let def_id = self.alloc_def(
                            DefKind::ExternType,
                            name,
                            item_id,
                            item.visibility,
                            owner,
                        );
                        self.alloc_type_params(def_id, &e.type_params);
                    }
                }
                ItemKind::ExternBlock(eb) => {
                    let span = self.hir.source_map.item_span(item_id);
                    if !is_valid_extern_specifier(&eb.from) {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0003,
                                format!("invalid extern module specifier `{}`", eb.from),
                            )
                            .with_primary_label(
                                span,
                                "expected `npm:<pkg>` or relative `.mjs` specifier",
                            ),
                        );
                    }
                    for (idx, efn) in eb.fns.iter().enumerate() {
                        let Some(name) = efn.name else {
                            continue;
                        };
                        let efn_span = Span::new(self.hir.file, efn.range);
                        let raw = u32::try_from(self.state.defs.len()).unwrap_or_else(|_| {
                            ice!("definition table overflow");
                        });
                        let id = DefId(raw);
                        self.state.defs.push(DefInfo {
                            id,
                            file: self.hir.file,
                            kind: DefKind::ExternFn,
                            name: DefName::Named(name),
                            item_id: Some(item_id),
                            visibility: efn.visibility,
                            owner,
                            span: efn_span,
                        });
                        self.extern_fn_defs.insert((item_id, idx), id);
                        self.state.extern_fn_sources.insert(id, eb.from.clone());
                        self.alloc_type_params(id, &efn.sig.type_params);

                        let entry = ScopeEntry {
                            target: ScopeTarget::Def(DefKind::ExternFn, id),
                            visibility: efn.visibility,
                            span: efn_span,
                        };
                        if let Err(prev_span) = self.state.scopes.insert(owner, name, entry) {
                            self.emit_duplicate_def(name, efn_span, prev_span);
                        }
                    }
                }
                ItemKind::Use(_) => {}
            }
        }
    }

    fn insert_scope_binding(
        &mut self,
        owner: ScopeOwner,
        alias: Symbol,
        entry: ScopeEntry,
        from_file: Option<FileId>,
        is_namespace: bool,
    ) {
        if let Err(prev_span) = self.state.scopes.insert(owner, alias, entry) {
            self.emit_duplicate_binding(alias, entry.span, prev_span);
            return;
        }
        if let ScopeTarget::Def(target_kind, target_id) = entry.target {
            self.reexports.push(Reexport {
                owner,
                target_kind,
                target_id,
                alias,
                visibility: entry.visibility,
                from_file,
                is_namespace,
            });
        }
    }

    pub(crate) fn process_uses_fixed_point(&mut self, items: &[ItemId], owner: ScopeOwner) {
        // First process all external `from "..." use ...` declarations across all inline mods.
        self.process_external_uses(items, owner);
        // Track pending local `use` aliases per scope so a forward-referencing `use` never falls
        // back to an outer scope while an inner scope still has an unresolved `use` for that name.
        let mut pending_aliases: FxIndexMap<ScopeOwner, FxIndexMap<Symbol, usize>> = fx_index_map();
        self.collect_pending_local_use_aliases(items, owner, &mut pending_aliases);
        // Converge local `use` / `pub use` to a fixed point so forward declarations across
        // sibling or nested inline modules resolve regardless of declaration order.
        let mut resolved_bindings: FxIndexSet<(ItemId, usize)> = fx_index_set();
        loop {
            let mut progress = false;
            self.process_local_uses(
                items,
                owner,
                &mut resolved_bindings,
                &mut pending_aliases,
                false,
                &mut progress,
            );
            if !progress {
                break;
            }
        }
        let mut dummy_progress = false;
        self.process_local_uses(
            items,
            owner,
            &mut resolved_bindings,
            &mut pending_aliases,
            true,
            &mut dummy_progress,
        );
    }

    fn collect_pending_local_use_aliases(
        &self,
        items: &[ItemId],
        owner: ScopeOwner,
        pending: &mut FxIndexMap<ScopeOwner, FxIndexMap<Symbol, usize>>,
    ) {
        for &item_id in items {
            match &self.hir.items[item_id].kind {
                ItemKind::Mod(m) => {
                    if let Some(&mod_def) = self.item_defs.get(&item_id) {
                        self.collect_pending_local_use_aliases(
                            &m.items,
                            ScopeOwner::InlineMod(mod_def),
                            pending,
                        );
                    }
                }
                ItemKind::Use(u) if u.from.is_none() => {
                    let entry = pending.entry(owner).or_insert_with(fx_index_map);
                    for binding in &u.bindings {
                        // A bare self-import (`use X;`) imports `X` from an enclosing scope rather
                        // than introducing a new shadowed target in `owner`.
                        let is_bare_self =
                            binding.path.len() == 1 && binding.path[0] == binding.alias;
                        if !is_bare_self {
                            *entry.entry(binding.alias).or_insert(0) += 1;
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn process_external_uses(&mut self, items: &[ItemId], owner: ScopeOwner) {
        for &item_id in items {
            let item = &self.hir.items[item_id];
            match &item.kind {
                ItemKind::Mod(m) => {
                    if let Some(&mod_def) = self.item_defs.get(&item_id) {
                        self.with_inline_mod_scope(mod_def, |r| {
                            r.process_external_uses(&m.items, ScopeOwner::InlineMod(mod_def));
                        });
                    }
                }
                ItemKind::Use(u) => {
                    let Some(from) = &u.from else {
                        continue;
                    };
                    let spec = &from.specifier;
                    let spec_span = Span::new(self.hir.file, from.range);
                    match classify_specifier(spec) {
                        SpecifierKind::Npm(_) => {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0205,
                                    format!(
                                        "`npm:` specifier `{spec}` is only allowed in `extern` blocks"
                                    ),
                                )
                                .with_primary_label(
                                    spec_span,
                                    "use `from \"npm:...\" extern { ... }` instead",
                                ),
                            );
                        }
                        SpecifierKind::Std(mod_name) => {
                            let Some(std_mod) = StdModule::from_name(mod_name) else {
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0204,
                                        format!("unknown standard library module `std:{mod_name}`"),
                                    )
                                    .with_primary_label(spec_span, "unknown `std:` module"),
                                );
                                continue;
                            };
                            for binding in &u.bindings {
                                let bspan = Span::new(self.hir.file, binding.range);
                                if binding.is_namespace {
                                    let orig_opt =
                                        binding.path.first().map(|&s| self.interner.resolve(s));
                                    let target = if let Some(orig) = orig_opt
                                        && let Some(ty) = StdBuiltinType::lookup(std_mod, orig)
                                    {
                                        ScopeTarget::StdType(ty)
                                    } else if let Some(orig) = orig_opt
                                        && let Some(func) =
                                            StdBuiltinFn::lookup_in_std(std_mod, orig)
                                    {
                                        ScopeTarget::StdFn(func)
                                    } else {
                                        ScopeTarget::StdMod(std_mod)
                                    };
                                    self.insert_scope_binding(
                                        owner,
                                        binding.alias,
                                        ScopeEntry {
                                            target,
                                            visibility: item.visibility,
                                            span: bspan,
                                        },
                                        None,
                                        false,
                                    );
                                } else if binding.path.len() == 1 {
                                    let orig = self.interner.resolve(binding.path[0]);
                                    if let Some(ty) = StdBuiltinType::lookup(std_mod, orig) {
                                        self.insert_scope_binding(
                                            owner,
                                            binding.alias,
                                            ScopeEntry {
                                                target: ScopeTarget::StdType(ty),
                                                visibility: item.visibility,
                                                span: bspan,
                                            },
                                            None,
                                            false,
                                        );
                                    } else if let Some(func) =
                                        StdBuiltinFn::lookup_in_std(std_mod, orig)
                                    {
                                        self.insert_scope_binding(
                                            owner,
                                            binding.alias,
                                            ScopeEntry {
                                                target: ScopeTarget::StdFn(func),
                                                visibility: item.visibility,
                                                span: bspan,
                                            },
                                            None,
                                            false,
                                        );
                                    } else {
                                        self.state.diagnostics.push(
                                            Diagnostic::error(
                                                ErrorCode::E0200,
                                                format!("`{orig}` not found in `std:{mod_name}`"),
                                            )
                                            .with_primary_label(
                                                bspan,
                                                "unresolved standard library item",
                                            ),
                                        );
                                    }
                                } else {
                                    let full: Vec<&str> = binding
                                        .path
                                        .iter()
                                        .map(|s| self.interner.resolve(*s))
                                        .collect();
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0200,
                                            format!(
                                                "`{}` not found in `std:{mod_name}`",
                                                full.join("::")
                                            ),
                                        )
                                        .with_primary_label(
                                            bspan,
                                            "unresolved standard library item",
                                        ),
                                    );
                                }
                            }
                        }
                        SpecifierKind::Invalid => {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0003,
                                    format!("invalid module specifier `{spec}`"),
                                )
                                .with_primary_label(
                                    spec_span,
                                    "expected `./*.yuzu`, `../*.yuzu`, `#/*.yuzu`, or `std:*`",
                                ),
                            );
                        }
                        SpecifierKind::Relative(_) | SpecifierKind::Rooted(_) => {
                            let Some(&target_file) =
                                self.import_map.get(&(self.hir.file, spec.clone()))
                            else {
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0001,
                                        format!("cannot resolve module file `{spec}`"),
                                    )
                                    .with_primary_label(spec_span, "module file not found"),
                                );
                                continue;
                            };
                            for binding in &u.bindings {
                                let bspan = Span::new(self.hir.file, binding.range);
                                if binding.is_namespace {
                                    if let Some(&root_def) =
                                        self.state.file_root_defs.get(&target_file)
                                    {
                                        self.insert_scope_binding(
                                            owner,
                                            binding.alias,
                                            ScopeEntry {
                                                target: ScopeTarget::Def(
                                                    DefKind::FileMod,
                                                    root_def,
                                                ),
                                                visibility: item.visibility,
                                                span: bspan,
                                            },
                                            Some(target_file),
                                            true,
                                        );
                                    }
                                } else {
                                    match self.resolve_in_external_file(
                                        target_file,
                                        &binding.path,
                                        bspan,
                                    ) {
                                        Ok((entry, diags)) => {
                                            self.state.diagnostics.extend(diags);
                                            let (from_file, is_namespace) = match entry.target {
                                                ScopeTarget::Def(DefKind::FileMod, target_id) => (
                                                    Some(
                                                        self.state.defs[target_id.0 as usize].file,
                                                    ),
                                                    true,
                                                ),
                                                ScopeTarget::Def(_, _) => {
                                                    (Some(target_file), false)
                                                }
                                                _ => (None, false),
                                            };
                                            self.insert_scope_binding(
                                                owner,
                                                binding.alias,
                                                ScopeEntry {
                                                    target: entry.target,
                                                    visibility: item.visibility,
                                                    span: bspan,
                                                },
                                                from_file,
                                                is_namespace,
                                            );
                                        }
                                        Err(diags) => self.state.diagnostics.extend(diags),
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn has_pending_shadowing_use(
        &self,
        owner: ScopeOwner,
        first_seg: Symbol,
        self_alias: Symbol,
        pending_aliases: &FxIndexMap<ScopeOwner, FxIndexMap<Symbol, usize>>,
    ) -> bool {
        for &scope in self.scope_stack.iter().rev() {
            if self.state.scopes.get(scope, first_seg).is_some() {
                return false;
            }
            if let Some(count) = pending_aliases
                .get(&scope)
                .and_then(|m| m.get(&first_seg))
                .copied()
            {
                let effective = if scope == owner && self_alias == first_seg {
                    count.saturating_sub(1)
                } else {
                    count
                };
                if effective > 0 {
                    return true;
                }
            }
        }
        false
    }

    fn process_local_uses(
        &mut self,
        items: &[ItemId],
        owner: ScopeOwner,
        resolved_bindings: &mut FxIndexSet<(ItemId, usize)>,
        pending_aliases: &mut FxIndexMap<ScopeOwner, FxIndexMap<Symbol, usize>>,
        emit_errors: bool,
        progress: &mut bool,
    ) {
        for &item_id in items {
            let item = &self.hir.items[item_id];
            match &item.kind {
                ItemKind::Mod(m) => {
                    if let Some(&mod_def) = self.item_defs.get(&item_id) {
                        self.with_inline_mod_scope(mod_def, |r| {
                            r.process_local_uses(
                                &m.items,
                                ScopeOwner::InlineMod(mod_def),
                                resolved_bindings,
                                pending_aliases,
                                emit_errors,
                                progress,
                            );
                        });
                    }
                }
                ItemKind::Use(u) if u.from.is_none() => {
                    for (idx, binding) in u.bindings.iter().enumerate() {
                        if resolved_bindings.contains(&(item_id, idx)) {
                            continue;
                        }
                        if let Some(&first_seg) = binding.path.first()
                            && self.has_pending_shadowing_use(
                                owner,
                                first_seg,
                                binding.alias,
                                pending_aliases,
                            )
                        {
                            if emit_errors {
                                let bspan = Span::new(self.hir.file, binding.range);
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0200,
                                        format!(
                                            "cyclic or unresolved local `use` binding `{}`",
                                            self.interner.resolve(first_seg)
                                        ),
                                    )
                                    .with_primary_label(
                                        bspan,
                                        "cannot resolve due to cyclic or unresolved local `use`",
                                    ),
                                );
                            }
                            continue;
                        }
                        let bspan = Span::new(self.hir.file, binding.range);
                        match self.resolve_use_target(&binding.path, bspan) {
                            Ok((entry, target_vis, diags)) => {
                                self.state.diagnostics.extend(diags);
                                resolved_bindings.insert((item_id, idx));
                                let is_bare_self =
                                    binding.path.len() == 1 && binding.path[0] == binding.alias;
                                if !is_bare_self
                                    && let Some(count) = pending_aliases
                                        .get_mut(&owner)
                                        .and_then(|m| m.get_mut(&binding.alias))
                                {
                                    *count = count.saturating_sub(1);
                                }
                                *progress = true;
                                if item.visibility == Visibility::Public
                                    && target_vis == Visibility::Private
                                {
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0208,
                                            format!(
                                                "cannot re-export private item `{}` with `pub use`",
                                                self.interner.resolve(binding.alias)
                                            ),
                                        )
                                        .with_primary_label(bspan, "private item re-exported here")
                                        .with_secondary_label(
                                            entry.span,
                                            "defined as private here",
                                        ),
                                    );
                                }
                                let (from_file, is_namespace) = match entry.target {
                                    ScopeTarget::Def(DefKind::FileMod, target_id) => {
                                        (Some(self.state.defs[target_id.0 as usize].file), true)
                                    }
                                    _ => (None, false),
                                };
                                self.insert_scope_binding(
                                    owner,
                                    binding.alias,
                                    ScopeEntry {
                                        target: entry.target,
                                        visibility: item.visibility,
                                        span: bspan,
                                    },
                                    from_file,
                                    is_namespace,
                                );
                            }
                            Err(diags) => {
                                if emit_errors {
                                    self.state.diagnostics.extend(diags);
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// Pure segment stepper returning `Ok((entry, privacy_diagnostics))` or `Err(diagnostics)`.
    pub(crate) fn step_target_segments(
        &self,
        mut cur: ScopeEntry,
        mut prev_name: DefName,
        rest: &[Symbol],
        span: Span,
    ) -> Result<(ScopeEntry, Vec<Diagnostic>), Vec<Diagnostic>> {
        let mut diagnostics = Vec::new();
        for (idx, &seg) in rest.iter().enumerate() {
            match cur.target {
                ScopeTarget::Def(DefKind::Mod, id) => {
                    let target_owner = ScopeOwner::InlineMod(id);
                    let Some(next) = self.state.scopes.get(target_owner, seg) else {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0200,
                                format!(
                                    "`{}` not found in module `{}`",
                                    self.interner.resolve(seg),
                                    self.state.defs[id.0 as usize].name.display(self.interner)
                                ),
                            )
                            .with_primary_label(span, "unresolved member"),
                        );
                        return Err(diagnostics);
                    };
                    if next.visibility == Visibility::Private
                        && !self.scope_stack.contains(&target_owner)
                    {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0203,
                                format!(
                                    "`{}` is private to module `{}`",
                                    self.interner.resolve(seg),
                                    self.state.defs[id.0 as usize].name.display(self.interner)
                                ),
                            )
                            .with_primary_label(span, "private item accessed here")
                            .with_secondary_label(next.span, "defined as private here"),
                        );
                    }
                    cur = next;
                    prev_name = DefName::Named(seg);
                }
                ScopeTarget::Def(DefKind::FileMod, id) => {
                    let target_owner = ScopeOwner::File(self.state.defs[id.0 as usize].file);
                    let Some(next) = self.state.scopes.get(target_owner, seg) else {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0200,
                                format!(
                                    "`{}` not found in imported module",
                                    self.interner.resolve(seg)
                                ),
                            )
                            .with_primary_label(span, "unresolved imported item"),
                        );
                        return Err(diagnostics);
                    };
                    if next.visibility == Visibility::Private
                        && !self.scope_stack.contains(&target_owner)
                    {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0203,
                                format!(
                                    "`{}` is private in imported module",
                                    self.interner.resolve(seg)
                                ),
                            )
                            .with_primary_label(span, "private item imported here")
                            .with_secondary_label(next.span, "defined as private here"),
                        );
                    }
                    cur = next;
                    prev_name = DefName::Named(seg);
                }
                ScopeTarget::StdMod(std_mod) => {
                    let name = self.interner.resolve(seg);
                    if idx + 1 < rest.len() {
                        diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0200,
                                format!("`{name}` is not a module"),
                            )
                            .with_primary_label(span, "expected module"),
                        );
                        return Err(diagnostics);
                    }
                    if let Some(ty) = StdBuiltinType::lookup(std_mod, name) {
                        return Ok((
                            ScopeEntry {
                                target: ScopeTarget::StdType(ty),
                                visibility: Visibility::Public,
                                span: cur.span,
                            },
                            diagnostics,
                        ));
                    }
                    if let Some(func) = StdBuiltinFn::lookup_in_std(std_mod, name) {
                        return Ok((
                            ScopeEntry {
                                target: ScopeTarget::StdFn(func),
                                visibility: Visibility::Public,
                                span: cur.span,
                            },
                            diagnostics,
                        ));
                    }
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0200,
                            format!(
                                "`{name}` not found in standard module `{}`",
                                prev_name.display(self.interner)
                            ),
                        )
                        .with_primary_label(span, "unresolved standard library item"),
                    );
                    return Err(diagnostics);
                }
                _ => {
                    diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0200,
                            format!("`{}` is not a module", prev_name.display(self.interner)),
                        )
                        .with_primary_label(span, "expected module"),
                    );
                    return Err(diagnostics);
                }
            }
        }
        Ok((cur, diagnostics))
    }

    fn resolve_use_target(
        &self,
        segments: &[Symbol],
        span: Span,
    ) -> Result<(ScopeEntry, Visibility, Vec<Diagnostic>), Vec<Diagnostic>> {
        let Some(&first) = segments.first() else {
            return Err(Vec::new());
        };
        let Some(cur) = self.state.scopes.lookup_lexical(&self.scope_stack, first) else {
            let full: Vec<&str> = segments.iter().map(|s| self.interner.resolve(*s)).collect();
            return Err(vec![
                Diagnostic::error(
                    ErrorCode::E0200,
                    format!("unresolved path `{}`", full.join("::")),
                )
                .with_primary_label(span, "not found in this scope"),
            ]);
        };
        let (entry, diags) =
            self.step_target_segments(cur, DefName::Named(first), &segments[1..], span)?;
        let target_vis = match entry.target {
            ScopeTarget::Def(_, id) => self.state.defs[id.0 as usize].visibility,
            ScopeTarget::StdMod(_) | ScopeTarget::StdType(_) | ScopeTarget::StdFn(_) => {
                Visibility::Public
            }
        };
        Ok((entry, target_vis, diags))
    }

    fn resolve_in_external_file(
        &self,
        target_file: FileId,
        segments: &[Symbol],
        span: Span,
    ) -> Result<(ScopeEntry, Vec<Diagnostic>), Vec<Diagnostic>> {
        let Some(&root_def) = self.state.file_root_defs.get(&target_file) else {
            return Err(Vec::new());
        };
        let root_info = &self.state.defs[root_def.0 as usize];
        self.step_target_segments(
            ScopeEntry {
                target: ScopeTarget::Def(DefKind::FileMod, root_def),
                visibility: Visibility::Public,
                span: root_info.span,
            },
            root_info.name,
            segments,
            span,
        )
    }
}
