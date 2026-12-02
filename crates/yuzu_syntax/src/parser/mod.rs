//! Event-based recursive-descent + Pratt parser producing a lossless `rowan` CST.

mod event;
mod expr;
mod item;
mod lookahead;
mod pat;
mod sink;
mod stmt;
mod ty;

use rowan::GreenNode;
use yuzu_base::{FileId, Span, TextRange, TextSize, ice};
use yuzu_diagnostics::{Diagnostic, ErrorCode};

use crate::ast::{AstNode, SourceFile};
use crate::lexer::{Token, lex};
use crate::{SyntaxKind, SyntaxNode};

use self::event::{CompletedMarker, Event, Marker};

#[derive(Clone, Debug)]
pub struct Parse {
    green: GreenNode,
    diagnostics: Vec<Diagnostic>,
}

impl Parse {
    #[must_use]
    pub fn syntax(&self) -> SyntaxNode {
        SyntaxNode::new_root(self.green.clone())
    }

    #[must_use]
    pub fn tree(&self) -> SourceFile {
        SourceFile::cast(self.syntax())
            .unwrap_or_else(|| ice!("Parse root must always be SOURCE_FILE"))
    }

    #[must_use]
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    #[must_use]
    pub fn into_diagnostics(self) -> Vec<Diagnostic> {
        self.diagnostics
    }
}

/// Parse `source` into a lossless CST and collect any lexical/syntax diagnostics.
#[must_use]
pub fn parse(file_id: FileId, source: &str) -> Parse {
    let lexed = lex(file_id, source);
    let mut non_trivia = Vec::new();
    let mut token_offsets = Vec::with_capacity(lexed.tokens.len());
    let mut offset: u32 = 0;

    for (idx, tok) in lexed.tokens.iter().enumerate() {
        token_offsets.push(TextSize::from(offset));
        offset = offset.saturating_add(u32::from(tok.len));
        if !tok.kind.is_trivia() {
            non_trivia.push(idx);
        }
    }

    let mut parser = Parser {
        file_id,
        source,
        tokens: &lexed.tokens,
        token_offsets: &token_offsets,
        non_trivia: &non_trivia,
        pos: 0,
        events: Vec::new(),
        diagnostics: lexed.diagnostics,
        restrictions: ExprRestrictions::UNRESTRICTED,
    };
    parser.parse_source_file();

    let green = sink::build_green_tree(source, &lexed.tokens, &non_trivia, parser.events);
    Parse {
        green,
        diagnostics: parser.diagnostics,
    }
}

/// Disambiguation flags scoped to expression sub-contexts.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(super) struct ExprRestrictions {
    /// False inside control-flow header expressions (`if`/`while`/`for`/`match`/`provide`)
    /// so `(cond) { ... }` is never misparsed as a block-bodied closure.
    pub(super) allow_brace_closure: bool,
    /// False at the top level of a `match`/`catch` guard (`pat if expr => body`) so `(y) => 1`
    /// does not steal the arm separator.
    pub(super) allow_fat_arrow_closure: bool,
}

impl ExprRestrictions {
    pub(super) const UNRESTRICTED: Self = Self {
        allow_brace_closure: true,
        allow_fat_arrow_closure: true,
    };
    pub(super) const HEADER: Self = Self {
        allow_brace_closure: false,
        allow_fat_arrow_closure: true,
    };
    pub(super) const GUARD: Self = Self {
        allow_brace_closure: true,
        allow_fat_arrow_closure: false,
    };
}

struct Parser<'a> {
    file_id: FileId,
    source: &'a str,
    tokens: &'a [Token],
    token_offsets: &'a [TextSize],
    non_trivia: &'a [usize],
    pos: usize,
    events: Vec<Event>,
    diagnostics: Vec<Diagnostic>,
    restrictions: ExprRestrictions,
}

impl<'a> Parser<'a> {
    fn is_item_start(&self) -> bool {
        match self.current() {
            SyntaxKind::KW_PUB
            | SyntaxKind::KW_MOD
            | SyntaxKind::KW_TYPE
            | SyntaxKind::KW_OPAQUE
            | SyntaxKind::KW_CONST
            | SyntaxKind::KW_FROM
            | SyntaxKind::KW_USE
            | SyntaxKind::KW_EXTERN
            | SyntaxKind::KW_FN => true,
            SyntaxKind::KW_COMPTIME | SyntaxKind::KW_ASYNC => self.nth(1) == SyntaxKind::KW_FN,
            _ => false,
        }
    }

    fn parse_source_file(&mut self) {
        let m = self.start();
        while !self.at_eof() {
            let before = self.pos;
            if self.is_item_start() {
                self.parse_item();
            } else {
                self.parse_stmt_or_tail_expr(false);
            }
            if self.pos == before {
                let err_m = self.start();
                self.error_at_current(ErrorCode::E0104, "unexpected token at top level");
                self.bump();
                self.complete(err_m, SyntaxKind::ERROR_NODE);
            }
        }
        self.complete(m, SyntaxKind::SOURCE_FILE);
    }

    fn with_restrictions<R>(
        &mut self,
        restrictions: ExprRestrictions,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let prev = self.restrictions;
        self.restrictions = restrictions;
        let result = f(self);
        self.restrictions = prev;
        result
    }

    fn current(&self) -> SyntaxKind {
        self.nth(0)
    }

    fn nth(&self, n: usize) -> SyntaxKind {
        self.non_trivia
            .get(self.pos + n)
            .and_then(|&tok_idx| self.tokens.get(tok_idx))
            .map_or(SyntaxKind::EOF, |t| t.kind)
    }

    fn nth_text(&self, n: usize) -> &'a str {
        let Some(&tok_idx) = self.non_trivia.get(self.pos + n) else {
            return "";
        };
        let start = usize::from(self.token_offsets[tok_idx]);
        let end = start + usize::from(self.tokens[tok_idx].len);
        self.source.get(start..end).unwrap_or("")
    }

    fn at(&self, kind: SyntaxKind) -> bool {
        self.current() == kind
    }

    fn at_contextual_kw(&self, kw: &str) -> bool {
        self.at(SyntaxKind::IDENT) && self.nth_text(0) == kw
    }

    fn at_eof(&self) -> bool {
        self.pos >= self.non_trivia.len()
    }

    fn current_span(&self) -> Span {
        if let Some(&tok_idx) = self.non_trivia.get(self.pos) {
            let start = self.token_offsets[tok_idx];
            let end = start + self.tokens[tok_idx].len;
            Span::new(self.file_id, TextRange::new(start, end))
        } else {
            let end = TextSize::of(self.source);
            Span::new(self.file_id, TextRange::empty(end))
        }
    }

    fn start(&mut self) -> Marker {
        let pos = self.events.len();
        self.events.push(Event::Tombstone);
        Marker::new(pos)
    }

    fn complete(&mut self, m: Marker, kind: SyntaxKind) -> CompletedMarker {
        let pos = m.disarm();
        self.events[pos] = Event::Start {
            kind,
            forward_parent: None,
        };
        self.events.push(Event::Finish);
        CompletedMarker { pos }
    }

    fn abandon(&mut self, m: Marker) {
        let pos = m.disarm();
        self.events[pos] = Event::Tombstone;
    }

    fn precede(&mut self, cm: CompletedMarker) -> Marker {
        let new_m = self.start();
        if let Event::Start {
            ref mut forward_parent,
            ..
        } = self.events[cm.pos]
        {
            *forward_parent = Some(new_m.pos - cm.pos);
        } else {
            ice!("CompletedMarker must point to Event::Start");
        }
        new_m
    }

    fn completed_kind(&self, cm: CompletedMarker) -> Option<SyntaxKind> {
        match self.events.get(cm.pos) {
            Some(Event::Start { kind, .. }) => Some(*kind),
            _ => None,
        }
    }

    fn bump(&mut self) {
        if !self.at_eof() {
            self.pos += 1;
            self.events.push(Event::Token);
        }
    }

    fn eat(&mut self, kind: SyntaxKind) -> bool {
        if self.at(kind) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, kind: SyntaxKind) -> bool {
        if self.eat(kind) {
            true
        } else {
            self.error_at_current(
                ErrorCode::E0104,
                format!(
                    "expected {}, found {}",
                    kind.display_name(),
                    self.current().display_name()
                ),
            );
            false
        }
    }

    /// Parse a delimited, separator-separated list with guaranteed forward progress on recovery.
    fn parse_delimited(
        &mut self,
        close: SyntaxKind,
        sep: SyntaxKind,
        mut parse_elem: impl FnMut(&mut Self) -> bool,
    ) {
        while !self.at(close) && !self.at_eof() {
            let before = self.pos;
            let parsed = parse_elem(self);
            if !parsed {
                if self.pos == before {
                    self.bump();
                }
                continue;
            }
            if !self.eat(sep) {
                break;
            }
            if self.pos == before {
                self.bump();
            }
        }
    }

    fn error_at_current(&mut self, code: ErrorCode, message: impl Into<String>) {
        let msg = message.into();
        let span = self.current_span();
        self.diagnostics
            .push(Diagnostic::error(code, msg.clone()).with_primary_label(span, msg));
    }

    fn has_trivia_before(&self, n: usize) -> bool {
        let idx = self.pos + n;
        if idx == 0 {
            return false;
        }
        let Some(&cur_tok) = self.non_trivia.get(idx) else {
            return false;
        };
        let Some(&prev_tok) = self.non_trivia.get(idx - 1) else {
            return false;
        };
        cur_tok > prev_tok + 1
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    #[test]
    fn parses_core_yuzu_program_losslessly() {
        let src = r#"
/// Doc comment
pub mod Math {
  pub fn add(a: Int, b: Int) -> Int {
    a + b
  }
}

pub fn main() -> Int {
  let mut sum = 0;
  for x in [1, 2, 3] {
    sum = sum + x;
  }
  let res = sum |> Math::add(10);
  res
}
"#;
        let parsed = parse(FileId::new(0), src);
        assert!(
            parsed.diagnostics().is_empty(),
            "{:?}",
            parsed.diagnostics()
        );
        assert_eq!(parsed.syntax().text().to_string(), src);
    }

    #[test]
    fn parses_spec_section_10_order_sample_without_syntax_errors() {
        let src = r#"
from "std:json" use Json;

pub mod Email {
  pub opaque type T = String;

  pub fn parse(s: String) -> T ! { Throw<[#InvalidEmail(String)]> } {
    if !String::contains(s, "@") {
      throw #InvalidEmail(s);
    }
    s
  }

  pub fn parseJson(v: Json::Value) -> T ! { Throw<[#InvalidEmail(String) | #ExpectedString]> } {
    match v {
      #Str(s) => parse(s),
      _       => throw #ExpectedString,
    }
  }

  pub fn toStr(e: T) -> String { e }
}

type CreateOrderInput = {
  email: Email::T,
  note: Option<String>,
};

fn withId<..R>(rec: { ..R }) -> { id: String, ..R } ! { Ask<{ idGen: IdGen }> } {
  let { idGen } = perform Ask();
  { ...rec, id: idGen.nextUuid() }
}

pub async fn handlePostOrder(rawBody: String) -> HttpResponse
  ! { Ask<{ db: Db, idGen: IdGen, metrics: Metrics }>, Throw<[#DbUnavailable]> }
{
  try {
    let input = Json::decode<CreateOrderInput>(rawBody);
    let order = input |> withId();
    let { db, metrics } = perform Ask();
    await db.saveOrder(order.id, Email::toStr(order.email), order.note);
    (async () => {
      await metrics.increment("order.created");
    })();
    Http::json(201, { orderId: order.id })
  } catch err {
    #InvalidJson | #TypeMismatch(_) | #ExpectedString => Http::json(400, { error: "malformed_json" }),
    #InvalidEmail(addr)                               => Http::json(422, { error: "invalid_email", addr }),
  }
}
"#;
        let parsed = parse(FileId::new(0), src);
        assert!(
            parsed.diagnostics().is_empty(),
            "{:?}",
            parsed.diagnostics()
        );
        assert_eq!(parsed.syntax().text().to_string(), src);
    }

    #[test]
    fn rejects_chained_comparisons_and_bare_pipe() {
        let p1 = parse(FileId::new(0), "fn f() -> Bool { 1 < 2 < 3 }");
        assert!(p1.diagnostics().iter().any(|d| d.code == ErrorCode::E0105));

        let p2 = parse(FileId::new(0), "fn f(x: Int) -> Int { x |> inc }");
        assert!(p2.diagnostics().iter().any(|d| d.code == ErrorCode::E0107));

        let p3 = parse(
            FileId::new(0),
            "fn f(a: Int, b: Int) -> Int { if (a > 0) { match (a, b) { (1, 2) => 3, _ => 4 } } else { 0 } }",
        );
        assert!(p3.diagnostics().is_empty(), "{:?}", p3.diagnostics());
    }

    #[test]
    fn handles_lookahead_edge_cases_and_human_readable_errors() {
        let p_method = parse(FileId::new(0), "fn f(o: A) -> Int { o.get<Int>(1) }");
        assert!(
            p_method.diagnostics().is_empty(),
            "{:?}",
            p_method.diagnostics()
        );

        let p_cmp = parse(
            FileId::new(0),
            "fn f(a: Int, b: Int, c: Int) -> (Bool, Bool) { (a < b, c > (1 + 2)) }",
        );
        assert!(p_cmp.diagnostics().is_empty(), "{:?}", p_cmp.diagnostics());

        let p_pub_extern = parse(
            FileId::new(0),
            "pub from \"npm:x\" extern { fn a() -> Int; }",
        );
        assert!(
            p_pub_extern
                .diagnostics()
                .iter()
                .any(|d| d.message.contains("extern blocks cannot be `pub`")),
            "{:?}",
            p_pub_extern.diagnostics()
        );

        let p_semi = parse(FileId::new(0), "fn f() -> Int { let x = 1 }");
        assert!(
            p_semi
                .diagnostics()
                .iter()
                .any(|d| d.message.contains("`;`") && !d.message.contains("KW_SEMI")),
            "{:?}",
            p_semi.diagnostics()
        );

        let p_header_closures = parse(
            FileId::new(0),
            "fn f(x: Int) -> Int { let a = match async () { 1 } { g => g }; let b = match (y: Int) -> Int { y } { g => g(x) }; match x { y if (y) => 1, _ => b } }",
        );
        assert!(
            p_header_closures.diagnostics().is_empty(),
            "{:?}",
            p_header_closures.diagnostics()
        );
    }

    #[test]
    fn parses_top_level_statements_and_disambiguates_comptime_and_async() {
        let valid = r#"
const C: Int = 1;
comptime if true {
  let _a = 1;
}
comptime for x in [1, 2] {
  let _b = x;
}
async () => 1;
(async () => { 2 })();
fn helper() -> Int { 3 }
if true {
  helper();
}
"#;
        let parsed = parse(FileId::new(0), valid);
        assert!(
            parsed.diagnostics().is_empty(),
            "{:?}",
            parsed.diagnostics()
        );
        assert_eq!(parsed.syntax().text().to_string(), valid);
        assert_eq!(parsed.tree().items().count(), 2);
        assert_eq!(parsed.tree().stmts().count(), 5);

        let missing_semi = parse(FileId::new(0), "fn run() -> Int { 1 }\nrun()");
        assert!(
            missing_semi
                .diagnostics()
                .iter()
                .any(|d| d.code == ErrorCode::E0104),
            "expected E0104 for top-level non-block expr without `;`, got {:?}",
            missing_semi.diagnostics()
        );
    }

    #[test]
    fn parses_block_stmt_boundary_typed_match_closure_and_rejects_empty_lists() {
        // Block-like statement followed by unary `-x` must parse as two statements, not subtraction.
        let p_block_unary = parse(
            FileId::new(0),
            "fn f(c: Bool, x: Int) -> Int { if c { 1; }\n -x }",
        );
        assert!(
            p_block_unary.diagnostics().is_empty(),
            "{:?}",
            p_block_unary.diagnostics()
        );
        let has_binary = p_block_unary
            .syntax()
            .descendants()
            .any(|n| n.kind() == SyntaxKind::BINARY_EXPR);
        let has_unary = p_block_unary
            .syntax()
            .descendants()
            .any(|n| n.kind() == SyntaxKind::UNARY_EXPR);
        assert!(
            !has_binary,
            "block stmt must not combine with following `-x`"
        );
        assert!(has_unary, "expected unary `-x` as tail expression");

        // Block-like statement followed by `(x)` or `!c` stays separated, and `let` / parenthesized
        // block-headed binary/pipe expressions, tail `throw`, and `() ! {} => ...` closures parse.
        for valid in [
            "fn f(c: Bool, x: Int) -> Int { if c { 1; }\n(x) }",
            "fn f(c: Bool) -> Bool { if c { 1; }\n!c }",
            "fn f(c: Bool) -> Int { let x = if c { 1 } else { 2 } + 3; x }",
            "fn f(c: Bool) -> Int { (if c { 1 } else { 2 }) + 3 }",
            "fn f() -> Int { ({ 1 }) + 2 }",
            "fn f(c: Bool) -> Int { (if c { 1 } else { 2 }) |> inc() }",
            "fn f(c: Bool) -> Int ! { Throw<[#A]> } { if c { 1 } else { throw #A } }",
            "fn f() -> Int ! { Throw<[#A]> } { throw #A }",
            "fn f() -> () -> Int { () ! {} => 1 }",
            "fn f() -> (Int) -> Int ! { Ask<{ a: Int }> } { (x: Int) ! { Ask<{ a: Int }> } { x } }",
        ] {
            let p = parse(FileId::new(0), valid);
            assert!(
                p.diagnostics().is_empty(),
                "expected `{valid}` to parse cleanly, got {:?}",
                p.diagnostics()
            );
        }

        // Unparenthesized binary/pipe operators after a block-like statement stop at the block boundary.
        for split_bad in [
            "fn f(c: Bool) -> Int { if c { 1 } else { 2 } + 3 }",
            "fn f() -> Int { { 1 } + 2 }",
            "fn f(c: Bool) -> Int { if c { 1 } else { 2 } |> inc() }",
        ] {
            let p = parse(FileId::new(0), split_bad);
            assert!(
                p.diagnostics().iter().any(|d| d.code == ErrorCode::E0104),
                "expected E0104 for unparenthesized operator after block stmt `{split_bad}`, got {:?}",
                p.diagnostics()
            );
        }

        // Typed brace closure in `match` scrutinee position.
        let p_closure = parse(
            FileId::new(0),
            "fn f() -> Int { match (y: Int) { y } { g => g(7) } }",
        );
        assert!(
            p_closure.diagnostics().is_empty(),
            "{:?}",
            p_closure.diagnostics()
        );

        // Compound expression starting with a block in a match arm still requires a comma.
        let p_arm = parse(
            FileId::new(0),
            "fn f(x: Int) -> Int { match x { 1 => { 1 } + 2 _ => 0 } }",
        );
        assert!(
            p_arm
                .diagnostics()
                .iter()
                .any(|d| d.code == ErrorCode::E0104),
            "expected E0104 for missing comma after block-headed binary match arm, got {:?}",
            p_arm.diagnostics()
        );

        // Empty variant types, trailing `|`, and empty `<>` type param/arg lists are rejected.
        for bad in [
            "type E = [];",
            "type E = [|];",
            "type E = [#A |];",
            "fn bad<>() -> Int { 1 }",
            "fn f() -> Int { id<>(1) }",
            "type E = Option<>;",
        ] {
            let p = parse(FileId::new(0), bad);
            assert!(
                p.diagnostics().iter().any(|d| d.code == ErrorCode::E0104),
                "expected E0104 for `{bad}`, got {:?}",
                p.diagnostics()
            );
        }
    }

    proptest! {
        #[test]
        fn lossless_round_trip_on_arbitrary_utf8(input in ".*") {
            let parsed = parse(FileId::new(0), &input);
            prop_assert_eq!(parsed.syntax().text().to_string(), input);
        }
    }
}
