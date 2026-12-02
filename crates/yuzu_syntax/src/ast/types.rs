//! Typed AST wrappers for type expressions and effect clauses.

use crate::{SyntaxKind, SyntaxNode, SyntaxToken};

use super::support::{
    AstNode, ast_node, child, child_after_token, children, first_token, has_token, path_segments,
};

ast_node!(PathType, PATH_TYPE);
ast_node!(UnitType, UNIT_TYPE);
ast_node!(TupleType, TUPLE_TYPE);
ast_node!(RecordType, RECORD_TYPE);
ast_node!(FieldType, FIELD_TYPE);
ast_node!(RowTailType, ROW_TAIL_TYPE);
ast_node!(VariantType, VARIANT_TYPE);
ast_node!(VariantCase, VARIANT_CASE);
ast_node!(FnType, FN_TYPE);
ast_node!(FnParamTypes, FN_PARAM_TYPES);
ast_node!(TypeArgs, TYPE_ARGS);
ast_node!(TypeArg, TYPE_ARG);
ast_node!(EffectClause, EFFECT_CLAUSE);
ast_node!(EffectItem, EFFECT_ITEM);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Type {
    Path(PathType),
    Unit(UnitType),
    Tuple(TupleType),
    Record(RecordType),
    Variant(VariantType),
    Fn(FnType),
}

impl AstNode for Type {
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            SyntaxKind::PATH_TYPE
                | SyntaxKind::UNIT_TYPE
                | SyntaxKind::TUPLE_TYPE
                | SyntaxKind::RECORD_TYPE
                | SyntaxKind::VARIANT_TYPE
                | SyntaxKind::FN_TYPE
        )
    }

    fn cast(node: SyntaxNode) -> Option<Self> {
        Some(match node.kind() {
            SyntaxKind::PATH_TYPE => Self::Path(PathType(node)),
            SyntaxKind::UNIT_TYPE => Self::Unit(UnitType(node)),
            SyntaxKind::TUPLE_TYPE => Self::Tuple(TupleType(node)),
            SyntaxKind::RECORD_TYPE => Self::Record(RecordType(node)),
            SyntaxKind::VARIANT_TYPE => Self::Variant(VariantType(node)),
            SyntaxKind::FN_TYPE => Self::Fn(FnType(node)),
            _ => return None,
        })
    }

    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::Path(n) => &n.0,
            Self::Unit(n) => &n.0,
            Self::Tuple(n) => &n.0,
            Self::Record(n) => &n.0,
            Self::Variant(n) => &n.0,
            Self::Fn(n) => &n.0,
        }
    }
}

impl PathType {
    #[must_use]
    pub fn segments(&self) -> Vec<String> {
        path_segments(&self.0)
    }

    #[must_use]
    pub fn type_args(&self) -> Option<TypeArgs> {
        child(&self.0)
    }
}

impl TupleType {
    pub fn elements(&self) -> impl Iterator<Item = Type> {
        children(&self.0)
    }
}

impl RecordType {
    pub fn fields(&self) -> impl Iterator<Item = FieldType> {
        children(&self.0)
    }

    #[must_use]
    pub fn row_tail(&self) -> Option<RowTailType> {
        child(&self.0)
    }
}

impl FieldType {
    #[must_use]
    pub fn name(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }

    #[must_use]
    pub fn ty(&self) -> Option<Type> {
        child(&self.0)
    }
}

impl RowTailType {
    #[must_use]
    pub fn name(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }
}

impl VariantType {
    pub fn cases(&self) -> impl Iterator<Item = VariantCase> {
        children(&self.0)
    }

    #[must_use]
    pub fn row_tail(&self) -> Option<RowTailType> {
        child(&self.0)
    }
}

impl VariantCase {
    #[must_use]
    pub fn tag(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::VARIANT_TAG)
    }

    #[must_use]
    pub fn payload(&self) -> Option<Type> {
        child(&self.0)
    }
}

impl FnType {
    #[must_use]
    pub fn is_async(&self) -> bool {
        has_token(&self.0, SyntaxKind::KW_ASYNC)
    }

    #[must_use]
    pub fn param_types(&self) -> Option<FnParamTypes> {
        child(&self.0)
    }

    #[must_use]
    pub fn ret_ty(&self) -> Option<Type> {
        child_after_token(&self.0, SyntaxKind::ARROW)
    }

    #[must_use]
    pub fn effect_clause(&self) -> Option<EffectClause> {
        child(&self.0)
    }
}

impl FnParamTypes {
    pub fn types(&self) -> impl Iterator<Item = Type> {
        children(&self.0)
    }
}

impl TypeArgs {
    pub fn args(&self) -> impl Iterator<Item = TypeArg> {
        children(&self.0)
    }
}

impl TypeArg {
    #[must_use]
    pub fn is_row_var(&self) -> bool {
        has_token(&self.0, SyntaxKind::DOT2)
    }

    #[must_use]
    pub fn row_name(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }

    #[must_use]
    pub fn ty(&self) -> Option<Type> {
        child(&self.0)
    }
}

impl EffectClause {
    pub fn items(&self) -> impl Iterator<Item = EffectItem> {
        children(&self.0)
    }
}

impl EffectItem {
    #[must_use]
    pub fn is_row_var(&self) -> bool {
        has_token(&self.0, SyntaxKind::DOT2)
    }

    #[must_use]
    pub fn name(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }

    #[must_use]
    pub fn type_args(&self) -> Option<TypeArgs> {
        child(&self.0)
    }
}
