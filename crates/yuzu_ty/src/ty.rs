//! Internal type, row, and effect representations backed by `la-arena`.

use la_arena::{Arena, Idx};
use yuzu_base::{FxIndexMap, Interner, Symbol, fx_index_map};

/// Compact handle to an allocated [`TyKind`].
pub type TyId = Idx<TyKind>;

/// Type inference variable identifier (`?T`).
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TyVarId(pub u32);

/// Row tail for record and variant rows (extensible for M2 Rémy row polymorphism).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum RowTail {
    Closed,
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
}

/// Polymorphic variant row: `[ #Tag1 | #Tag2(T) | ..tail ]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VariantRow {
    pub cases: FxIndexMap<Symbol, Option<TyId>>,
    pub tail: RowTail,
}

/// Effect row tail (extensible for M3 effect polymorphism).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum EffectTail {
    Closed,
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
    Infer(TyVarId),
    Error,
}

/// Arena storing all [`TyKind`] values for a compilation unit.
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
        self.alloc(TyKind::Variant(VariantRow {
            cases,
            tail: RowTail::Closed,
        }))
    }

    /// Construct standard `Result<T, E>` = `[#Ok(T) | #Err(E)]`.
    pub fn result_of(&mut self, ok_ty: TyId, err_ty: TyId, interner: &mut Interner) -> TyId {
        let ok = interner.intern("Ok");
        let err = interner.intern("Err");
        let mut cases = fx_index_map();
        cases.insert(ok, Some(ok_ty));
        cases.insert(err, Some(err_ty));
        self.alloc(TyKind::Variant(VariantRow {
            cases,
            tail: RowTail::Closed,
        }))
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
                let parts: Vec<String> = row
                    .fields
                    .iter()
                    .map(|(&k, &v)| {
                        format!("{}: {}", interner.resolve(k), self.display(v, interner))
                    })
                    .collect();
                if parts.is_empty() {
                    "{}".to_owned()
                } else {
                    format!("{{ {} }}", parts.join(", "))
                }
            }
            TyKind::Variant(row) => {
                let parts: Vec<String> = row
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
            TyKind::Infer(v) => format!("?T{}", v.0),
            TyKind::Error => "<error>".to_owned(),
        }
    }
}
