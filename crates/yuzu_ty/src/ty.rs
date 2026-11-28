//! Internal type, row, generic argument, and effect representations backed by `la-arena`.

use la_arena::{Arena, Idx};
use yuzu_base::{FxIndexMap, FxIndexSet, Interner, Symbol, fx_index_map, fx_index_set};
use yuzu_resolve::{DefId, ScopeOwner, TypeParamId};

/// Compact handle to an allocated [`TyKind`].
pub type TyId = Idx<TyKind>;

/// Type inference variable identifier (`?T`).
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TyVarId(pub u32);

/// Row inference variable identifier (`..?r` / `..?v`).
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RowVarId(pub u32);

/// Whether a row variable stands for a record row or a variant row.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum RowKind {
    Record,
    Variant,
}

/// Row tail for record and variant rows (Rémy row polymorphism).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum RowTail {
    Closed,
    Param(TypeParamId),
    Infer(RowVarId),
    Error,
}

/// Record row: `{ f1: T1, f2: T2, ..tail }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordRow {
    pub fields: FxIndexMap<Symbol, TyId>,
    pub tail: RowTail,
}

impl RecordRow {
    #[must_use]
    pub fn closed(fields: FxIndexMap<Symbol, TyId>) -> Self {
        Self {
            fields,
            tail: RowTail::Closed,
        }
    }

    #[must_use]
    pub fn open(fields: FxIndexMap<Symbol, TyId>, tail: RowTail) -> Self {
        Self { fields, tail }
    }
}

/// Polymorphic variant row: `[ #Tag1 | #Tag2(T) | ..tail ]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VariantRow {
    pub cases: FxIndexMap<Symbol, Option<TyId>>,
    pub tail: RowTail,
}

impl VariantRow {
    #[must_use]
    pub fn closed(cases: FxIndexMap<Symbol, Option<TyId>>) -> Self {
        Self {
            cases,
            tail: RowTail::Closed,
        }
    }

    #[must_use]
    pub fn open(cases: FxIndexMap<Symbol, Option<TyId>>, tail: RowTail) -> Self {
        Self { cases, tail }
    }
}

/// Generic argument passed to a parameterized `type`, `opaque type`, or `extern type`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GenericArg {
    Type(TyId),
    RecordRow(RecordRow),
    VariantRow(VariantRow),
}

/// Effect row tail (extensible for M3 effect polymorphism).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum EffectTail {
    Closed,
    Param(TypeParamId),
    Error,
}

/// Effect row: `! { Ask<R>, Throw<V>, ..tail }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EffectRow {
    pub ask: Option<RecordRow>,
    pub throw: Option<VariantRow>,
    pub tail: EffectTail,
}

impl EffectRow {
    #[must_use]
    pub const fn pure() -> Self {
        Self {
            ask: None,
            throw: None,
            tail: EffectTail::Closed,
        }
    }
}

/// Metadata for an `opaque type` definition.
#[derive(Clone, Debug)]
pub struct OpaqueDefInfo {
    pub def_id: DefId,
    pub name: Symbol,
    pub owner: ScopeOwner,
    pub type_params: Vec<TypeParamId>,
    pub underlying: TyId,
}

/// Metadata for a (potentially recursive) `type` alias definition.
#[derive(Clone, Debug)]
pub struct AliasDefInfo {
    pub def_id: DefId,
    pub name: Symbol,
    pub type_params: Vec<TypeParamId>,
    pub target: TyId,
    pub is_recursive: bool,
}

/// Core Yuzu semantic type representation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TyKind {
    Unit,
    Never,
    Bool,
    Int,
    Float,
    BigInt,
    String,
    Tuple(Vec<TyId>),
    Array(TyId),
    Dict(TyId, TyId),
    Task {
        ok: TyId,
        err: TyId,
    },
    Record(RecordRow),
    Variant(VariantRow),
    Fn {
        is_async: bool,
        params: Vec<TyId>,
        ret: TyId,
        effects: EffectRow,
    },
    Opaque {
        def_id: DefId,
        args: Vec<GenericArg>,
    },
    Extern {
        def_id: DefId,
        args: Vec<GenericArg>,
    },
    Alias {
        def_id: DefId,
        args: Vec<GenericArg>,
    },
    Param(TypeParamId),
    Infer(TyVarId),
    Error,
}

/// Arena storing all [`TyKind`] values and nominal/recursive type metadata for a compilation unit.
#[derive(Clone, Debug)]
pub struct TyInterner {
    arena: Arena<TyKind>,
    pub unit: TyId,
    pub never: TyId,
    pub bool: TyId,
    pub int: TyId,
    pub float: TyId,
    pub bigint: TyId,
    pub string: TyId,
    pub error: TyId,
    pub opaque_defs: FxIndexMap<DefId, OpaqueDefInfo>,
    pub alias_defs: FxIndexMap<DefId, AliasDefInfo>,
    pub extern_names: FxIndexMap<DefId, Symbol>,
    pub type_param_names: FxIndexMap<TypeParamId, Symbol>,
}

impl Default for TyInterner {
    fn default() -> Self {
        Self::new()
    }
}

impl TyInterner {
    #[must_use]
    pub fn new() -> Self {
        let mut arena = Arena::new();
        let unit = arena.alloc(TyKind::Unit);
        let never = arena.alloc(TyKind::Never);
        let bool = arena.alloc(TyKind::Bool);
        let int = arena.alloc(TyKind::Int);
        let float = arena.alloc(TyKind::Float);
        let bigint = arena.alloc(TyKind::BigInt);
        let string = arena.alloc(TyKind::String);
        let error = arena.alloc(TyKind::Error);
        Self {
            arena,
            unit,
            never,
            bool,
            int,
            float,
            bigint,
            string,
            error,
            opaque_defs: fx_index_map(),
            alias_defs: fx_index_map(),
            extern_names: fx_index_map(),
            type_param_names: fx_index_map(),
        }
    }

    pub fn alloc(&mut self, kind: TyKind) -> TyId {
        self.arena.alloc(kind)
    }

    #[must_use]
    pub fn get(&self, id: TyId) -> &TyKind {
        &self.arena[id]
    }

    /// Construct standard `Option<T>` = `[#Some(T) | #None]`.
    pub fn option_of(&mut self, inner: TyId, interner: &mut Interner) -> TyId {
        let some = interner.intern("Some");
        let none = interner.intern("None");
        let mut cases = fx_index_map();
        cases.insert(some, Some(inner));
        cases.insert(none, None);
        self.alloc(TyKind::Variant(VariantRow::closed(cases)))
    }

    /// Construct standard `Result<T, E>` = `[#Ok(T) | #Err(E)]`.
    pub fn result_of(&mut self, ok_ty: TyId, err_ty: TyId, interner: &mut Interner) -> TyId {
        let ok = interner.intern("Ok");
        let err = interner.intern("Err");
        let mut cases = fx_index_map();
        cases.insert(ok, Some(ok_ty));
        cases.insert(err, Some(err_ty));
        self.alloc(TyKind::Variant(VariantRow::closed(cases)))
    }

    /// Substitute `type_params` with `args` inside `ty`.
    pub fn substitute(&mut self, ty: TyId, params: &[TypeParamId], args: &[GenericArg]) -> TyId {
        if params.is_empty() {
            return ty;
        }
        let mut ty_map: FxIndexMap<TypeParamId, TyId> = fx_index_map();
        let mut rec_map: FxIndexMap<TypeParamId, RecordRow> = fx_index_map();
        let mut var_map: FxIndexMap<TypeParamId, VariantRow> = fx_index_map();
        for (&tp, arg) in params.iter().zip(args) {
            match arg {
                GenericArg::Type(t) => {
                    ty_map.insert(tp, *t);
                }
                GenericArg::RecordRow(r) => {
                    rec_map.insert(tp, r.clone());
                }
                GenericArg::VariantRow(v) => {
                    var_map.insert(tp, v.clone());
                }
            }
        }
        self.substitute_maps(ty, &ty_map, &rec_map, &var_map)
    }

    /// Substitute using explicit parameter-to-argument maps.
    pub fn substitute_maps(
        &mut self,
        ty: TyId,
        ty_map: &FxIndexMap<TypeParamId, TyId>,
        rec_map: &FxIndexMap<TypeParamId, RecordRow>,
        var_map: &FxIndexMap<TypeParamId, VariantRow>,
    ) -> TyId {
        match self.get(ty).clone() {
            TyKind::Unit
            | TyKind::Never
            | TyKind::Bool
            | TyKind::Int
            | TyKind::Float
            | TyKind::BigInt
            | TyKind::String
            | TyKind::Infer(_)
            | TyKind::Error => ty,
            TyKind::Param(tp) => ty_map.get(&tp).copied().unwrap_or(ty),
            TyKind::Tuple(elems) => {
                let ns = elems
                    .into_iter()
                    .map(|e| self.substitute_maps(e, ty_map, rec_map, var_map))
                    .collect();
                self.alloc(TyKind::Tuple(ns))
            }
            TyKind::Array(elem) => {
                let ne = self.substitute_maps(elem, ty_map, rec_map, var_map);
                self.alloc(TyKind::Array(ne))
            }
            TyKind::Dict(k, v) => {
                let nk = self.substitute_maps(k, ty_map, rec_map, var_map);
                let nv = self.substitute_maps(v, ty_map, rec_map, var_map);
                self.alloc(TyKind::Dict(nk, nv))
            }
            TyKind::Task { ok, err } => {
                let nok = self.substitute_maps(ok, ty_map, rec_map, var_map);
                let nerr = self.substitute_maps(err, ty_map, rec_map, var_map);
                self.alloc(TyKind::Task { ok: nok, err: nerr })
            }
            TyKind::Record(row) => {
                let nr = self.substitute_record_row(row, ty_map, rec_map, var_map);
                self.alloc(TyKind::Record(nr))
            }
            TyKind::Variant(row) => {
                let nr = self.substitute_variant_row(row, ty_map, rec_map, var_map);
                self.alloc(TyKind::Variant(nr))
            }
            TyKind::Fn {
                is_async,
                params,
                ret,
                effects,
            } => {
                let np = params
                    .into_iter()
                    .map(|p| self.substitute_maps(p, ty_map, rec_map, var_map))
                    .collect();
                let nr = self.substitute_maps(ret, ty_map, rec_map, var_map);
                let ask = effects
                    .ask
                    .map(|r| self.substitute_record_row(r, ty_map, rec_map, var_map));
                let throw = effects
                    .throw
                    .map(|v| self.substitute_variant_row(v, ty_map, rec_map, var_map));
                self.alloc(TyKind::Fn {
                    is_async,
                    params: np,
                    ret: nr,
                    effects: EffectRow {
                        ask,
                        throw,
                        tail: effects.tail,
                    },
                })
            }
            TyKind::Opaque { def_id, args } => {
                let nargs = self.substitute_generic_args(args, ty_map, rec_map, var_map);
                self.alloc(TyKind::Opaque {
                    def_id,
                    args: nargs,
                })
            }
            TyKind::Extern { def_id, args } => {
                let nargs = self.substitute_generic_args(args, ty_map, rec_map, var_map);
                self.alloc(TyKind::Extern {
                    def_id,
                    args: nargs,
                })
            }
            TyKind::Alias { def_id, args } => {
                let nargs = self.substitute_generic_args(args, ty_map, rec_map, var_map);
                self.alloc(TyKind::Alias {
                    def_id,
                    args: nargs,
                })
            }
        }
    }

    fn substitute_generic_args(
        &mut self,
        args: Vec<GenericArg>,
        ty_map: &FxIndexMap<TypeParamId, TyId>,
        rec_map: &FxIndexMap<TypeParamId, RecordRow>,
        var_map: &FxIndexMap<TypeParamId, VariantRow>,
    ) -> Vec<GenericArg> {
        args.into_iter()
            .map(|a| match a {
                GenericArg::Type(t) => {
                    GenericArg::Type(self.substitute_maps(t, ty_map, rec_map, var_map))
                }
                GenericArg::RecordRow(r) => {
                    GenericArg::RecordRow(self.substitute_record_row(r, ty_map, rec_map, var_map))
                }
                GenericArg::VariantRow(v) => {
                    GenericArg::VariantRow(self.substitute_variant_row(v, ty_map, rec_map, var_map))
                }
            })
            .collect()
    }

    pub fn substitute_record_row(
        &mut self,
        row: RecordRow,
        ty_map: &FxIndexMap<TypeParamId, TyId>,
        rec_map: &FxIndexMap<TypeParamId, RecordRow>,
        var_map: &FxIndexMap<TypeParamId, VariantRow>,
    ) -> RecordRow {
        let mut fields = fx_index_map();
        for (k, v) in row.fields {
            fields.insert(k, self.substitute_maps(v, ty_map, rec_map, var_map));
        }
        let tail = match row.tail {
            RowTail::Param(tp) => {
                if let Some(sub) = rec_map.get(&tp) {
                    for (&k, &v) in &sub.fields {
                        fields.entry(k).or_insert(v);
                    }
                    sub.tail
                } else {
                    RowTail::Param(tp)
                }
            }
            other => other,
        };
        RecordRow { fields, tail }
    }

    pub fn substitute_variant_row(
        &mut self,
        row: VariantRow,
        ty_map: &FxIndexMap<TypeParamId, TyId>,
        rec_map: &FxIndexMap<TypeParamId, RecordRow>,
        var_map: &FxIndexMap<TypeParamId, VariantRow>,
    ) -> VariantRow {
        let mut cases = fx_index_map();
        for (tag, payload) in row.cases {
            let np = payload.map(|p| self.substitute_maps(p, ty_map, rec_map, var_map));
            cases.insert(tag, np);
        }
        let tail = match row.tail {
            RowTail::Param(tp) => {
                if let Some(sub) = var_map.get(&tp) {
                    for (&tag, &p) in &sub.cases {
                        cases.entry(tag).or_insert(p);
                    }
                    sub.tail
                } else {
                    RowTail::Param(tp)
                }
            }
            other => other,
        };
        VariantRow { cases, tail }
    }

    /// Expand a single head layer if `id` is a `TyKind::Alias` or a transparent `TyKind::Opaque`.
    pub fn expand_head(
        &mut self,
        mut id: TyId,
        transparent_scopes: &FxIndexSet<ScopeOwner>,
    ) -> TyId {
        let mut seen = fx_index_set();
        while seen.insert(id) {
            match self.get(id).clone() {
                TyKind::Alias { def_id, args } => {
                    if let Some(info) = self.alias_defs.get(&def_id).cloned() {
                        id = self.substitute(info.target, &info.type_params, &args);
                    } else {
                        break;
                    }
                }
                TyKind::Opaque { def_id, args } => {
                    if let Some(info) = self.opaque_defs.get(&def_id).cloned()
                        && transparent_scopes.contains(&info.owner)
                    {
                        id = self.substitute(info.underlying, &info.type_params, &args);
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        id
    }

    /// Format a type cleanly for diagnostic messages.
    #[must_use]
    pub fn display(&self, id: TyId, interner: &Interner) -> String {
        match self.get(id) {
            TyKind::Unit => "Unit".to_owned(),
            TyKind::Never => "Never".to_owned(),
            TyKind::Bool => "Bool".to_owned(),
            TyKind::Int => "Int".to_owned(),
            TyKind::Float => "Float".to_owned(),
            TyKind::BigInt => "BigInt".to_owned(),
            TyKind::String => "String".to_owned(),
            TyKind::Tuple(elems) => {
                let parts: Vec<String> = elems.iter().map(|&e| self.display(e, interner)).collect();
                format!("({})", parts.join(", "))
            }
            TyKind::Array(elem) => format!("Array<{}>", self.display(*elem, interner)),
            TyKind::Dict(k, v) => format!(
                "Dict<{}, {}>",
                self.display(*k, interner),
                self.display(*v, interner)
            ),
            TyKind::Task { ok, err } => format!(
                "Task<{}, {}>",
                self.display(*ok, interner),
                self.display(*err, interner)
            ),
            TyKind::Record(row) => {
                let mut parts: Vec<String> = row
                    .fields
                    .iter()
                    .map(|(&k, &v)| {
                        format!("{}: {}", interner.resolve(k), self.display(v, interner))
                    })
                    .collect();
                if let Some(tail_str) = self.display_tail(row.tail, interner) {
                    parts.push(tail_str);
                }
                if parts.is_empty() {
                    "{}".to_owned()
                } else {
                    format!("{{ {} }}", parts.join(", "))
                }
            }
            TyKind::Variant(row) => {
                let mut parts: Vec<String> = row
                    .cases
                    .iter()
                    .map(|(&tag, payload)| match payload {
                        Some(ty) => format!(
                            "#{}({})",
                            interner.resolve(tag),
                            self.display(*ty, interner)
                        ),
                        None => format!("#{}", interner.resolve(tag)),
                    })
                    .collect();
                if let Some(tail_str) = self.display_tail(row.tail, interner) {
                    parts.push(tail_str);
                }
                format!("[{}]", parts.join(" | "))
            }
            TyKind::Fn {
                is_async,
                params,
                ret,
                ..
            } => {
                let prefix = if *is_async { "async " } else { "" };
                let ps: Vec<String> = params.iter().map(|&p| self.display(p, interner)).collect();
                format!(
                    "{prefix}({}) -> {}",
                    ps.join(", "),
                    self.display(*ret, interner)
                )
            }
            TyKind::Opaque { def_id, args } => {
                let name = self
                    .opaque_defs
                    .get(def_id)
                    .map(|info| interner.resolve(info.name).to_owned())
                    .unwrap_or_else(|| format!("opaque#{}", def_id.0));
                self.display_named_args(&name, args, interner)
            }
            TyKind::Extern { def_id, args } => {
                let name = self
                    .extern_names
                    .get(def_id)
                    .map(|sym| interner.resolve(*sym).to_owned())
                    .unwrap_or_else(|| format!("extern#{}", def_id.0));
                self.display_named_args(&name, args, interner)
            }
            TyKind::Alias { def_id, args } => {
                let name = self
                    .alias_defs
                    .get(def_id)
                    .map(|info| interner.resolve(info.name).to_owned())
                    .unwrap_or_else(|| format!("type#{}", def_id.0));
                self.display_named_args(&name, args, interner)
            }
            TyKind::Param(tp) => self
                .type_param_names
                .get(tp)
                .map(|sym| interner.resolve(*sym).to_owned())
                .unwrap_or_else(|| format!("T{}", tp.0)),
            TyKind::Infer(v) => format!("?T{}", v.0),
            TyKind::Error => "<error>".to_owned(),
        }
    }

    fn display_tail(&self, tail: RowTail, interner: &Interner) -> Option<String> {
        match tail {
            RowTail::Closed => None,
            RowTail::Param(tp) => {
                let name = self
                    .type_param_names
                    .get(&tp)
                    .map(|sym| interner.resolve(*sym).to_owned())
                    .unwrap_or_else(|| format!("R{}", tp.0));
                Some(format!("..{name}"))
            }
            RowTail::Infer(v) => Some(format!("..?r{}", v.0)),
            RowTail::Error => Some("..<error>".to_owned()),
        }
    }

    fn display_named_args(&self, name: &str, args: &[GenericArg], interner: &Interner) -> String {
        if args.is_empty() {
            return name.to_owned();
        }
        let rendered: Vec<String> = args
            .iter()
            .map(|a| match a {
                GenericArg::Type(t) => self.display(*t, interner),
                GenericArg::RecordRow(r) => {
                    if let Some(t) = self.display_tail(r.tail, interner) {
                        t
                    } else {
                        "{}".to_owned()
                    }
                }
                GenericArg::VariantRow(v) => {
                    if let Some(t) = self.display_tail(v.tail, interner) {
                        t
                    } else {
                        "[]".to_owned()
                    }
                }
            })
            .collect();
        format!("{name}<{}>", rendered.join(", "))
    }
}
