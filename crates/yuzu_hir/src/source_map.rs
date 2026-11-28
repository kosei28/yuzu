//! Source span and desugaring origin side-table for HIR nodes.

use la_arena::ArenaMap;
use yuzu_base::{FileId, Span, TextRange};

use crate::id::{ExprId, ItemId, PatId, StmtId, TypeExprId};

/// Origin metadata preserving syntactic source information across desugaring.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum ExprOrigin {
    Direct(TextRange),
    DesugaredPipe {
        pipe_range: TextRange,
        callee_range: TextRange,
    },
    RecordShorthand(TextRange),
    ImplicitUnit(TextRange),
}

impl ExprOrigin {
    #[must_use]
    pub const fn primary_range(self) -> TextRange {
        match self {
            Self::Direct(r)
            | Self::RecordShorthand(r)
            | Self::ImplicitUnit(r)
            | Self::DesugaredPipe { pipe_range: r, .. } => r,
        }
    }
}

/// Side-table mapping every HIR arena ID back to its source [`Span`].
#[derive(Clone, Debug)]
pub struct HirSourceMap {
    pub file: FileId,
    pub items: ArenaMap<ItemId, TextRange>,
    pub exprs: ArenaMap<ExprId, ExprOrigin>,
    pub stmts: ArenaMap<StmtId, TextRange>,
    pub pats: ArenaMap<PatId, TextRange>,
    pub types: ArenaMap<TypeExprId, TextRange>,
}

impl HirSourceMap {
    #[must_use]
    pub fn new(file: FileId) -> Self {
        Self {
            file,
            items: ArenaMap::default(),
            exprs: ArenaMap::default(),
            stmts: ArenaMap::default(),
            pats: ArenaMap::default(),
            types: ArenaMap::default(),
        }
    }

    #[must_use]
    pub fn item_span(&self, id: ItemId) -> Span {
        let range = self
            .items
            .get(id)
            .copied()
            .unwrap_or_else(|| TextRange::empty(0.into()));
        Span::new(self.file, range)
    }

    #[must_use]
    pub fn expr_span(&self, id: ExprId) -> Span {
        let range = self
            .exprs
            .get(id)
            .map_or_else(|| TextRange::empty(0.into()), |o| o.primary_range());
        Span::new(self.file, range)
    }

    #[must_use]
    pub fn stmt_span(&self, id: StmtId) -> Span {
        let range = self
            .stmts
            .get(id)
            .copied()
            .unwrap_or_else(|| TextRange::empty(0.into()));
        Span::new(self.file, range)
    }

    #[must_use]
    pub fn pat_span(&self, id: PatId) -> Span {
        let range = self
            .pats
            .get(id)
            .copied()
            .unwrap_or_else(|| TextRange::empty(0.into()));
        Span::new(self.file, range)
    }

    #[must_use]
    pub fn type_span(&self, id: TypeExprId) -> Span {
        let range = self
            .types
            .get(id)
            .copied()
            .unwrap_or_else(|| TextRange::empty(0.into()));
        Span::new(self.file, range)
    }
}
