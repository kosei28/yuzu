//! Token and composite CST node kinds for Yuzu (`rowan::Language`).

use yuzu_base::ice;

macro_rules! define_syntax_kinds {
    ($( $variant:ident => $display:literal ),* $(,)?) => {
        #[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        #[repr(u16)]
        #[allow(non_camel_case_types)]
        pub enum SyntaxKind {
            $($variant,)*
            #[doc(hidden)]
            __LAST,
        }

        impl SyntaxKind {
            #[must_use]
            pub const fn display_name(self) -> &'static str {
                match self {
                    $(Self::$variant => $display,)*
                    Self::__LAST => "<invalid>",
                }
            }

            #[must_use]
            fn from_u16(code: u16) -> Self {
                const ALL: &[SyntaxKind] = &[$(SyntaxKind::$variant),*];
                ALL.get(code as usize)
                    .copied()
                    .unwrap_or_else(|| ice!("SyntaxKind index out of bounds: {code}"))
            }
        }
    };
}

define_syntax_kinds! {
    // Trivia
    WHITESPACE => "whitespace",
    LINE_COMMENT => "line comment",
    BLOCK_COMMENT => "block comment",
    DOC_COMMENT => "doc comment",

    // Keywords (31)
    KW_AS => "`as`",
    KW_ASYNC => "`async`",
    KW_AWAIT => "`await`",
    KW_BREAK => "`break`",
    KW_CATCH => "`catch`",
    KW_COMPTIME => "`comptime`",
    KW_CONST => "`const`",
    KW_CONTINUE => "`continue`",
    KW_ELSE => "`else`",
    KW_EXTERN => "`extern`",
    KW_FALSE => "`false`",
    KW_FN => "`fn`",
    KW_FOR => "`for`",
    KW_FROM => "`from`",
    KW_IF => "`if`",
    KW_IN => "`in`",
    KW_LET => "`let`",
    KW_MATCH => "`match`",
    KW_MOD => "`mod`",
    KW_MUT => "`mut`",
    KW_OPAQUE => "`opaque`",
    KW_PERFORM => "`perform`",
    KW_PROVIDE => "`provide`",
    KW_PUB => "`pub`",
    KW_RETURN => "`return`",
    KW_THROW => "`throw`",
    KW_TRUE => "`true`",
    KW_TRY => "`try`",
    KW_TYPE => "`type`",
    KW_USE => "`use`",
    KW_WHILE => "`while`",

    // Literals & Identifiers
    IDENT => "identifier",
    VARIANT_TAG => "variant tag",
    INT_LIT => "integer literal",
    FLOAT_LIT => "float literal",
    BIGINT_LIT => "BigInt literal",
    STRING_LIT => "string literal",

    // Punctuation & Operators
    L_PAREN => "`(`",
    R_PAREN => "`)`",
    L_BRACE => "`{`",
    R_BRACE => "`}`",
    L_BRACKET => "`[`",
    R_BRACKET => "`]`",
    COMMA => "`,`",
    SEMI => "`;`",
    COLON => "`:`",
    COLON2 => "`::`",
    DOT => "`.`",
    DOT2 => "`..`",
    DOT3 => "`...`",
    ARROW => "`->`",
    FAT_ARROW => "`=>`",
    PIPE_GT => "`|>`",
    PIPE => "`|`",
    PIPE2 => "`||`",
    AMP2 => "`&&`",
    BANG => "`!`",
    EQ => "`=`",
    EQ2 => "`==`",
    BANG_EQ => "`!=`",
    LT => "`<`",
    LT_EQ => "`<=`",
    GT => "`>`",
    GT_EQ => "`>=`",
    PLUS => "`+`",
    PLUS2 => "`++`",
    MINUS => "`-`",
    STAR => "`*`",
    SLASH => "`/`",
    UNDERSCORE => "`_`",

    // Special Tokens
    ERROR => "invalid token",
    EOF => "end of file",

    // Composite CST Nodes
    SOURCE_FILE => "source file",
    ERROR_NODE => "syntax error",

    // Items
    MOD_DECL => "module declaration",
    TYPE_DECL => "type alias declaration",
    OPAQUE_DECL => "opaque type declaration",
    CONST_DECL => "const declaration",
    USE_DECL => "use declaration",
    USE_TREE => "use tree",
    USE_MEMBER => "use member",
    EXTERN_DECL => "extern type declaration",
    EXTERN_BLOCK => "extern block",
    EXTERN_FN => "extern function declaration",
    FN_DECL => "function declaration",
    TYPE_PARAMS => "type parameters",
    TYPE_PARAM => "type parameter",
    PARAM_LIST => "parameter list",
    PARAM => "parameter",
    EFFECT_CLAUSE => "effect clause",
    EFFECT_ITEM => "effect item",

    // Types
    PATH_TYPE => "path type",
    UNIT_TYPE => "unit type",
    TUPLE_TYPE => "tuple type",
    RECORD_TYPE => "record type",
    FIELD_TYPE => "record field type",
    ROW_TAIL_TYPE => "row tail",
    VARIANT_TYPE => "variant type",
    VARIANT_CASE => "variant case",
    FN_TYPE => "function type",
    FN_PARAM_TYPES => "function parameter types",
    TYPE_ARGS => "type arguments",
    TYPE_ARG => "type argument",

    // Statements & Blocks
    BLOCK => "block",
    LET_STMT => "let statement",
    ASSIGN_STMT => "assignment statement",
    FOR_STMT => "for statement",
    WHILE_STMT => "while statement",
    RETURN_STMT => "return statement",
    THROW_STMT => "throw statement",
    BREAK_STMT => "break statement",
    CONTINUE_STMT => "continue statement",
    EXPR_STMT => "expression statement",

    // Expressions
    PIPE_EXPR => "pipe expression",
    BINARY_EXPR => "binary expression",
    UNARY_EXPR => "unary expression",
    FIELD_EXPR => "field access expression",
    CALL_EXPR => "call expression",
    ARG_LIST => "argument list",
    PATH_EXPR => "path expression",
    VARIANT_EXPR => "variant expression",
    RECORD_EXPR => "record expression",
    RECORD_FIELD => "record field",
    RECORD_SPREAD => "record spread",
    ARRAY_EXPR => "array expression",
    TUPLE_EXPR => "tuple expression",
    PAREN_EXPR => "parenthesized expression",
    UNIT_EXPR => "unit expression",
    IF_EXPR => "if expression",
    MATCH_EXPR => "match expression",
    MATCH_ARM => "match arm",
    MATCH_GUARD => "match guard",
    TRY_EXPR => "try expression",
    PERFORM_ASK_EXPR => "perform Ask expression",
    PROVIDE_EXPR => "provide expression",
    THROW_EXPR => "throw expression",
    CLOSURE_EXPR => "closure expression",
    CLOSURE_PARAM => "closure parameter",
    LITERAL_EXPR => "literal expression",

    // Patterns
    WILDCARD_PAT => "wildcard pattern",
    LITERAL_PAT => "literal pattern",
    IDENT_PAT => "identifier pattern",
    VARIANT_PAT => "variant pattern",
    TUPLE_PAT => "tuple pattern",
    RECORD_PAT => "record pattern",
    FIELD_PAT => "record field pattern",
    OR_PAT => "or pattern",
}

impl SyntaxKind {
    #[must_use]
    pub const fn is_trivia(self) -> bool {
        matches!(
            self,
            Self::WHITESPACE | Self::LINE_COMMENT | Self::BLOCK_COMMENT | Self::DOC_COMMENT
        )
    }

    #[must_use]
    pub const fn is_item_kind(self) -> bool {
        matches!(
            self,
            Self::MOD_DECL
                | Self::TYPE_DECL
                | Self::OPAQUE_DECL
                | Self::CONST_DECL
                | Self::USE_DECL
                | Self::EXTERN_DECL
                | Self::EXTERN_BLOCK
                | Self::FN_DECL
        )
    }

    #[must_use]
    pub const fn is_block_like_expr(self) -> bool {
        matches!(
            self,
            Self::IF_EXPR | Self::MATCH_EXPR | Self::TRY_EXPR | Self::PROVIDE_EXPR | Self::BLOCK
        )
    }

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

#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum YuzuLanguage {}

impl rowan::Language for YuzuLanguage {
    type Kind = SyntaxKind;

    fn kind_from_raw(raw: rowan::SyntaxKind) -> Self::Kind {
        let code = raw.0;
        if code >= SyntaxKind::__LAST as u16 {
            ice!("invalid raw SyntaxKind({code})");
        }
        SyntaxKind::from_u16(code)
    }

    fn kind_to_raw(kind: Self::Kind) -> rowan::SyntaxKind {
        rowan::SyntaxKind(kind as u16)
    }
}

pub type SyntaxNode = rowan::SyntaxNode<YuzuLanguage>;
pub type SyntaxToken = rowan::SyntaxToken<YuzuLanguage>;
pub type SyntaxElement = rowan::SyntaxElement<YuzuLanguage>;

#[cfg(test)]
mod tests {
    use rowan::Language;

    use super::*;

    #[test]
    fn syntax_kind_round_trip_matches_discriminants() {
        for raw in 0..(SyntaxKind::__LAST as u16) {
            let kind = YuzuLanguage::kind_from_raw(rowan::SyntaxKind(raw));
            assert_eq!(kind as u16, raw);
            assert!(!kind.display_name().is_empty());
        }
    }
}
