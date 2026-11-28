//! Token and composite CST node kinds for Yuzu (`rowan::Language`).

use yuzu_base::ice;

/// All lexical tokens and composite syntax nodes in the Yuzu CST.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u16)]
#[allow(non_camel_case_types)]
pub enum SyntaxKind {
    // --- Trivia ---
    WHITESPACE = 0,
    LINE_COMMENT,
    BLOCK_COMMENT,
    DOC_COMMENT,

    // --- Keywords (32) ---
    KW_AS,
    KW_ASYNC,
    KW_AWAIT,
    KW_BREAK,
    KW_CATCH,
    KW_COMPTIME,
    KW_CONST,
    KW_CONTINUE,
    KW_DETACH,
    KW_ELSE,
    KW_EXTERN,
    KW_FALSE,
    KW_FN,
    KW_FOR,
    KW_FROM,
    KW_IF,
    KW_IN,
    KW_LET,
    KW_MATCH,
    KW_MOD,
    KW_MUT,
    KW_OPAQUE,
    KW_PERFORM,
    KW_PROVIDE,
    KW_PUB,
    KW_RETURN,
    KW_THROW,
    KW_TRUE,
    KW_TRY,
    KW_TYPE,
    KW_USE,
    KW_WHILE,

    // --- Literals & Identifiers ---
    IDENT,
    VARIANT_TAG, // #Ident
    INT_LIT,
    FLOAT_LIT,
    BIGINT_LIT,
    STRING_LIT,

    // --- Punctuation & Operators ---
    L_PAREN,    // (
    R_PAREN,    // )
    L_BRACE,    // {
    R_BRACE,    // }
    L_BRACKET,  // [
    R_BRACKET,  // ]
    COMMA,      // ,
    SEMI,       // ;
    COLON,      // :
    COLON2,     // ::
    DOT,        // .
    DOT2,       // ..
    DOT3,       // ...
    ARROW,      // ->
    FAT_ARROW,  // =>
    PIPE_GT,    // |>
    PIPE,       // |
    PIPE2,      // ||
    AMP2,       // &&
    BANG,       // !
    EQ,         // =
    EQ2,        // ==
    BANG_EQ,    // !=
    LT,         // <
    LT_EQ,      // <=
    GT,         // >
    GT_EQ,      // >=
    PLUS,       // +
    PLUS2,      // ++
    MINUS,      // -
    STAR,       // *
    SLASH,      // /
    UNDERSCORE, // _

    // --- Special Tokens ---
    ERROR,
    EOF,

    // --- Composite CST Nodes ---
    SOURCE_FILE,
    ERROR_NODE,

    // Items
    MOD_DECL,
    TYPE_DECL,
    OPAQUE_DECL,
    CONST_DECL,
    USE_DECL,
    USE_TREE,
    USE_MEMBER,
    EXTERN_DECL,
    EXTERN_BLOCK,
    EXTERN_FN,
    FN_DECL,
    TYPE_PARAMS,
    TYPE_PARAM,
    PARAM_LIST,
    PARAM,
    EFFECT_CLAUSE,
    EFFECT_ITEM,

    // Types
    PATH_TYPE,
    UNIT_TYPE,
    TUPLE_TYPE,
    RECORD_TYPE,
    FIELD_TYPE,
    ROW_TAIL_TYPE,
    VARIANT_TYPE,
    VARIANT_CASE,
    FN_TYPE,
    TYPE_ARGS,
    TYPE_ARG,

    // Statements & Blocks
    BLOCK,
    LET_STMT,
    ASSIGN_STMT,
    FOR_STMT,
    WHILE_STMT,
    DETACH_STMT,
    RETURN_STMT,
    THROW_STMT,
    BREAK_STMT,
    CONTINUE_STMT,
    EXPR_STMT,

    // Expressions
    PIPE_EXPR,
    BINARY_EXPR,
    UNARY_EXPR,
    FIELD_EXPR,
    CALL_EXPR,
    ARG_LIST,
    PATH_EXPR,
    VARIANT_EXPR,
    RECORD_EXPR,
    RECORD_FIELD,
    RECORD_SPREAD,
    ARRAY_EXPR,
    TUPLE_EXPR,
    PAREN_EXPR,
    UNIT_EXPR,
    IF_EXPR,
    MATCH_EXPR,
    MATCH_ARM,
    TRY_EXPR,
    PERFORM_ASK_EXPR,
    PROVIDE_EXPR,
    THROW_EXPR,
    CLOSURE_EXPR,
    CLOSURE_PARAM,
    LITERAL_EXPR,

    // Patterns
    WILDCARD_PAT,
    LITERAL_PAT,
    IDENT_PAT,
    VARIANT_PAT,
    TUPLE_PAT,
    RECORD_PAT,
    FIELD_PAT,
    OR_PAT,

    #[doc(hidden)]
    __LAST,
}

impl SyntaxKind {
    /// Return `true` for tokens skipped automatically by the parser (`WHITESPACE`, comments).
    #[must_use]
    pub const fn is_trivia(self) -> bool {
        matches!(
            self,
            Self::WHITESPACE | Self::LINE_COMMENT | Self::BLOCK_COMMENT | Self::DOC_COMMENT
        )
    }

    /// Map an identifier slice to its keyword [`SyntaxKind`], if any.
    #[must_use]
    pub fn from_keyword(text: &str) -> Option<Self> {
        Some(match text {
            "as" => Self::KW_AS,
            "async" => Self::KW_ASYNC,
            "await" => Self::KW_AWAIT,
            "break" => Self::KW_BREAK,
            "catch" => Self::KW_CATCH,
            "comptime" => Self::KW_COMPTIME,
            "const" => Self::KW_CONST,
            "continue" => Self::KW_CONTINUE,
            "detach" => Self::KW_DETACH,
            "else" => Self::KW_ELSE,
            "extern" => Self::KW_EXTERN,
            "false" => Self::KW_FALSE,
            "fn" => Self::KW_FN,
            "for" => Self::KW_FOR,
            "from" => Self::KW_FROM,
            "if" => Self::KW_IF,
            "in" => Self::KW_IN,
            "let" => Self::KW_LET,
            "match" => Self::KW_MATCH,
            "mod" => Self::KW_MOD,
            "mut" => Self::KW_MUT,
            "opaque" => Self::KW_OPAQUE,
            "perform" => Self::KW_PERFORM,
            "provide" => Self::KW_PROVIDE,
            "pub" => Self::KW_PUB,
            "return" => Self::KW_RETURN,
            "throw" => Self::KW_THROW,
            "true" => Self::KW_TRUE,
            "try" => Self::KW_TRY,
            "type" => Self::KW_TYPE,
            "use" => Self::KW_USE,
            "while" => Self::KW_WHILE,
            "_" => Self::UNDERSCORE,
            _ => return None,
        })
    }
}

impl From<SyntaxKind> for rowan::SyntaxKind {
    fn from(kind: SyntaxKind) -> Self {
        Self(kind as u16)
    }
}

/// Marker type binding `rowan` to [`SyntaxKind`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum YuzuLanguage {}

impl rowan::Language for YuzuLanguage {
    type Kind = SyntaxKind;

    fn kind_from_raw(raw: rowan::SyntaxKind) -> Self::Kind {
        let code = raw.0;
        if code >= SyntaxKind::__LAST as u16 {
            ice!("invalid raw SyntaxKind({code})");
        }
        // Safe conversion without `unsafe`: exhaustive table generated via match?
        // Actually we can use a clean safe helper function!
        syntax_kind_from_u16(code)
    }

    fn kind_to_raw(kind: Self::Kind) -> rowan::SyntaxKind {
        rowan::SyntaxKind(kind as u16)
    }
}

/// Type aliases for Yuzu `rowan` CST nodes and tokens.
pub type SyntaxNode = rowan::SyntaxNode<YuzuLanguage>;
pub type SyntaxToken = rowan::SyntaxToken<YuzuLanguage>;
pub type SyntaxElement = rowan::SyntaxElement<YuzuLanguage>;

fn syntax_kind_from_u16(code: u16) -> SyntaxKind {
    use SyntaxKind::*;
    const ALL: &[SyntaxKind] = &[
        WHITESPACE,
        LINE_COMMENT,
        BLOCK_COMMENT,
        DOC_COMMENT,
        KW_AS,
        KW_ASYNC,
        KW_AWAIT,
        KW_BREAK,
        KW_CATCH,
        KW_COMPTIME,
        KW_CONST,
        KW_CONTINUE,
        KW_DETACH,
        KW_ELSE,
        KW_EXTERN,
        KW_FALSE,
        KW_FN,
        KW_FOR,
        KW_FROM,
        KW_IF,
        KW_IN,
        KW_LET,
        KW_MATCH,
        KW_MOD,
        KW_MUT,
        KW_OPAQUE,
        KW_PERFORM,
        KW_PROVIDE,
        KW_PUB,
        KW_RETURN,
        KW_THROW,
        KW_TRUE,
        KW_TRY,
        KW_TYPE,
        KW_USE,
        KW_WHILE,
        IDENT,
        VARIANT_TAG,
        INT_LIT,
        FLOAT_LIT,
        BIGINT_LIT,
        STRING_LIT,
        L_PAREN,
        R_PAREN,
        L_BRACE,
        R_BRACE,
        L_BRACKET,
        R_BRACKET,
        COMMA,
        SEMI,
        COLON,
        COLON2,
        DOT,
        DOT2,
        DOT3,
        ARROW,
        FAT_ARROW,
        PIPE_GT,
        PIPE,
        PIPE2,
        AMP2,
        BANG,
        EQ,
        EQ2,
        BANG_EQ,
        LT,
        LT_EQ,
        GT,
        GT_EQ,
        PLUS,
        PLUS2,
        MINUS,
        STAR,
        SLASH,
        UNDERSCORE,
        ERROR,
        EOF,
        SOURCE_FILE,
        ERROR_NODE,
        MOD_DECL,
        TYPE_DECL,
        OPAQUE_DECL,
        CONST_DECL,
        USE_DECL,
        USE_TREE,
        USE_MEMBER,
        EXTERN_DECL,
        EXTERN_BLOCK,
        EXTERN_FN,
        FN_DECL,
        TYPE_PARAMS,
        TYPE_PARAM,
        PARAM_LIST,
        PARAM,
        EFFECT_CLAUSE,
        EFFECT_ITEM,
        PATH_TYPE,
        UNIT_TYPE,
        TUPLE_TYPE,
        RECORD_TYPE,
        FIELD_TYPE,
        ROW_TAIL_TYPE,
        VARIANT_TYPE,
        VARIANT_CASE,
        FN_TYPE,
        TYPE_ARGS,
        TYPE_ARG,
        BLOCK,
        LET_STMT,
        ASSIGN_STMT,
        FOR_STMT,
        WHILE_STMT,
        DETACH_STMT,
        RETURN_STMT,
        THROW_STMT,
        BREAK_STMT,
        CONTINUE_STMT,
        EXPR_STMT,
        PIPE_EXPR,
        BINARY_EXPR,
        UNARY_EXPR,
        FIELD_EXPR,
        CALL_EXPR,
        ARG_LIST,
        PATH_EXPR,
        VARIANT_EXPR,
        RECORD_EXPR,
        RECORD_FIELD,
        RECORD_SPREAD,
        ARRAY_EXPR,
        TUPLE_EXPR,
        PAREN_EXPR,
        UNIT_EXPR,
        IF_EXPR,
        MATCH_EXPR,
        MATCH_ARM,
        TRY_EXPR,
        PERFORM_ASK_EXPR,
        PROVIDE_EXPR,
        THROW_EXPR,
        CLOSURE_EXPR,
        CLOSURE_PARAM,
        LITERAL_EXPR,
        WILDCARD_PAT,
        LITERAL_PAT,
        IDENT_PAT,
        VARIANT_PAT,
        TUPLE_PAT,
        RECORD_PAT,
        FIELD_PAT,
        OR_PAT,
    ];
    ALL.get(code as usize)
        .copied()
        .unwrap_or_else(|| ice!("SyntaxKind index out of bounds: {code}"))
}

#[cfg(test)]
mod tests {
    use rowan::Language;

    use super::*;

    #[test]
    fn syntax_kind_round_trip_matches_discriminants() {
        for raw in 0..(SyntaxKind::__LAST as u16) {
            let kind = YuzuLanguage::kind_from_raw(rowan::SyntaxKind(raw));
            assert_eq!(kind as u16, raw);
        }
    }
}
