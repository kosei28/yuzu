//! Event-based recursive-descent + Pratt parser producing a lossless `rowan` CST.

mod expr;
mod item;
mod pat;
mod stmt;
mod ty;

use rowan::{GreenNode, GreenNodeBuilder};
use yuzu_base::{FileId, Span, TextRange, TextSize, ice};
use yuzu_diagnostics::{Diagnostic, ErrorCode};

use crate::lexer::{Token, lex};
use crate::{SyntaxKind, SyntaxNode};

/// Result of parsing a single Yuzu source file.
#[derive(Clone, Debug)]
pub struct Parse {
    green: GreenNode,
    diagnostics: Vec<Diagnostic>,
}

impl Parse {
    /// Construct a typed [`SyntaxNode`] root over the parsed green tree.
    #[must_use]
    pub fn syntax(&self) -> SyntaxNode {
        SyntaxNode::new_root(self.green.clone())
    }

    /// Diagnostics produced during lexing and parsing.
    #[must_use]
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    /// Consume and return the collected diagnostics.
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
        allow_brace_closure: true,
        allow_fat_arrow_closure: true,
    };
    parser.parse_source_file();

    let green = build_green_tree(source, &lexed.tokens, &non_trivia, parser.events);
    Parse {
        green,
        diagnostics: parser.diagnostics,
    }
}

#[derive(Debug)]
enum Event {
    Start {
        kind: SyntaxKind,
        forward_parent: Option<usize>,
    },
    Finish,
    Token,
    Tombstone,
}

#[derive(Debug)]
struct Marker {
    pos: usize,
}

#[derive(Copy, Clone, Debug)]
struct CompletedMarker {
    pos: usize,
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
    /// False inside control-flow header expressions (`if`/`while`/`for`/`match`/`provide`)
    /// so `(cond) { ... }` or `(a, b) { ... }` is never misparsed as a block-bodied closure.
    allow_brace_closure: bool,
    /// False at the top level of a `match` / `catch` guard expression (`pat if expr => body`)
    /// so `(y) => 1` is parsed as parenthesized guard `(y)` followed by the arm's `=> 1`
    /// rather than a closure consuming the arm separator.
    allow_fat_arrow_closure: bool,
}

impl<'a> Parser<'a> {
    fn parse_source_file(&mut self) {
        let m = self.start();
        while !self.at_eof() {
            let before = self.pos;
            self.parse_item();
            if self.pos == before {
                // Guaranteed forward progress on unexpected token at top level
                let err_m = self.start();
                self.error_at_current(ErrorCode::E0104, "unexpected token at top level");
                self.bump();
                self.complete(err_m, SyntaxKind::ERROR_NODE);
            }
        }
        self.complete(m, SyntaxKind::SOURCE_FILE);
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
        Marker { pos }
    }

    fn complete(&mut self, m: Marker, kind: SyntaxKind) -> CompletedMarker {
        self.events[m.pos] = Event::Start {
            kind,
            forward_parent: None,
        };
        self.events.push(Event::Finish);
        CompletedMarker { pos: m.pos }
    }

    fn abandon(&mut self, m: Marker) {
        self.events[m.pos] = Event::Tombstone;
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
                format!("expected `{kind:?}`, found `{:?}`", self.current()),
            );
            false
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

    /// Lookahead: check if `<` at current position starts a balanced `<TypeArgs>(` call.
    fn is_type_arg_list_before_call(&self) -> bool {
        if !self.at(SyntaxKind::LT) || self.has_trivia_before(0) {
            return false;
        }
        let mut i = 1usize;
        let mut angle_depth = 1u32;
        let mut paren_depth = 0u32;
        let mut brace_depth = 0u32;
        let mut bracket_depth = 0u32;

        loop {
            match self.nth(i) {
                SyntaxKind::EOF | SyntaxKind::SEMI => return false,
                SyntaxKind::LT => angle_depth += 1,
                SyntaxKind::GT => {
                    angle_depth -= 1;
                    if angle_depth == 0 {
                        return i > 1
                            && paren_depth == 0
                            && brace_depth == 0
                            && bracket_depth == 0
                            && self.nth(i + 1) == SyntaxKind::L_PAREN
                            && !self.has_trivia_before(i + 1);
                    }
                }
                SyntaxKind::L_PAREN => paren_depth += 1,
                SyntaxKind::R_PAREN => {
                    if paren_depth == 0 {
                        return false;
                    }
                    paren_depth -= 1;
                }
                SyntaxKind::L_BRACE => brace_depth += 1,
                SyntaxKind::R_BRACE => {
                    if brace_depth == 0 {
                        return false;
                    }
                    brace_depth -= 1;
                }
                SyntaxKind::L_BRACKET => bracket_depth += 1,
                SyntaxKind::R_BRACKET => {
                    if bracket_depth == 0 {
                        return false;
                    }
                    bracket_depth -= 1;
                }
                // Only tokens that can legally appear at the current nesting depth inside a Yuzu
                // type argument list are permitted; expression operators (`&&`, `||`, `+`, `==`,
                // literals, record-field `:` at depth 0, etc.) immediately rule out `<TypeArgs>(`
                // so comparisons like `a < b && c > (1 + 2)` or `{ x: a < b, y: c > (1 + 2) }`
                // are never misparsed as generic calls.
                SyntaxKind::COLON if brace_depth > 0 => {}
                SyntaxKind::PIPE | SyntaxKind::VARIANT_TAG if bracket_depth > 0 => {}
                SyntaxKind::BANG if self.nth(i + 1) == SyntaxKind::L_BRACE => {}
                SyntaxKind::KW_ASYNC if self.nth(i + 1) == SyntaxKind::L_PAREN => {}
                SyntaxKind::IDENT
                | SyntaxKind::COMMA
                | SyntaxKind::COLON2
                | SyntaxKind::DOT2
                | SyntaxKind::ARROW => {}
                _ => return false,
            }
            i += 1;
        }
    }

    /// Lookahead: check if `(` at current position begins a closure `(params) [-> T] (=> | {)`.
    fn is_closure_start(&self) -> bool {
        if self.at(SyntaxKind::KW_ASYNC) && self.nth(1) == SyntaxKind::L_PAREN {
            return true;
        }
        if !self.at(SyntaxKind::L_PAREN) {
            return false;
        }
        let mut i = 1usize;
        let mut depth = 1u32;
        let mut valid_params = true;
        let mut expect_param_ident = true;

        while depth > 0 {
            match self.nth(i) {
                SyntaxKind::EOF => return false,
                SyntaxKind::L_PAREN => {
                    valid_params = false;
                    depth += 1;
                }
                SyntaxKind::R_PAREN => {
                    depth -= 1;
                    if depth == 0 {
                        i += 1;
                        break;
                    }
                }
                SyntaxKind::IDENT if depth == 1 && expect_param_ident => {
                    expect_param_ident = false;
                    // Optional `: Type` skipped until `,` or `)` at depth 1
                    if self.nth(i + 1) == SyntaxKind::COLON {
                        i += 2;
                        let mut nested = 0u32;
                        loop {
                            match self.nth(i) {
                                SyntaxKind::EOF => return false,
                                SyntaxKind::L_PAREN
                                | SyntaxKind::L_BRACE
                                | SyntaxKind::L_BRACKET
                                | SyntaxKind::LT => nested += 1,
                                SyntaxKind::R_BRACE | SyntaxKind::R_BRACKET | SyntaxKind::GT => {
                                    nested = nested.saturating_sub(1);
                                }
                                SyntaxKind::R_PAREN => {
                                    if nested == 0 {
                                        break;
                                    }
                                    nested -= 1;
                                }
                                SyntaxKind::COMMA if nested == 0 => break,
                                _ => {}
                            }
                            i += 1;
                        }
                        continue;
                    }
                }
                SyntaxKind::COMMA if depth == 1 && !expect_param_ident => {
                    expect_param_ident = true;
                }
                _ => {
                    valid_params = false;
                }
            }
            i += 1;
        }

        if !valid_params {
            return false;
        }

        match self.nth(i) {
            SyntaxKind::FAT_ARROW => self.allow_fat_arrow_closure,
            SyntaxKind::ARROW => true,
            SyntaxKind::L_BRACE => self.allow_brace_closure,
            _ => false,
        }
    }

    /// Lookahead: check if `{` in `PrimaryExpr` position starts a record literal rather than a block.
    fn is_record_literal_start(&self) -> bool {
        if !self.at(SyntaxKind::L_BRACE) {
            return false;
        }
        match self.nth(1) {
            // `{}` in expression position is always empty record literal
            SyntaxKind::R_BRACE => true,
            // `{ ...base, ... }`
            SyntaxKind::DOT3 => true,
            // `{ field: expr }` or `{ field, ... }`
            SyntaxKind::IDENT => matches!(self.nth(2), SyntaxKind::COLON | SyntaxKind::COMMA),
            _ => false,
        }
    }
}

fn is_item_kind(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::MOD_DECL
            | SyntaxKind::TYPE_DECL
            | SyntaxKind::OPAQUE_DECL
            | SyntaxKind::CONST_DECL
            | SyntaxKind::USE_DECL
            | SyntaxKind::EXTERN_DECL
            | SyntaxKind::EXTERN_BLOCK
            | SyntaxKind::FN_DECL
    )
}

fn build_green_tree(
    source: &str,
    tokens: &[Token],
    non_trivia: &[usize],
    mut events: Vec<Event>,
) -> GreenNode {
    let mut builder = GreenNodeBuilder::new();
    let mut raw_idx = 0usize;
    let mut byte_offset = 0usize;
    let mut non_trivia_cursor = 0usize;
    let mut started_root = false;

    let eat_trivia = |builder: &mut GreenNodeBuilder<'_>,
                      raw_idx: &mut usize,
                      byte_offset: &mut usize,
                      stop_at_doc: bool| {
        while let Some(tok) = tokens.get(*raw_idx) {
            if !tok.kind.is_trivia() {
                break;
            }
            if stop_at_doc && tok.kind == SyntaxKind::DOC_COMMENT {
                break;
            }
            let len = usize::from(tok.len);
            builder.token(tok.kind.into(), &source[*byte_offset..*byte_offset + len]);
            *byte_offset += len;
            *raw_idx += 1;
        }
    };

    for idx in 0..events.len() {
        let ev = std::mem::replace(&mut events[idx], Event::Tombstone);
        match ev {
            Event::Start {
                kind,
                forward_parent,
            } => {
                let mut kinds = vec![kind];
                let mut cur_idx = idx;
                let mut fp = forward_parent;
                while let Some(delta) = fp {
                    cur_idx += delta;
                    match std::mem::replace(&mut events[cur_idx], Event::Tombstone) {
                        Event::Start {
                            kind: parent_kind,
                            forward_parent: next_fp,
                        } => {
                            kinds.push(parent_kind);
                            fp = next_fp;
                        }
                        _ => ice!("forward_parent must point to Event::Start"),
                    }
                }
                if started_root {
                    let outermost = kinds.last().copied().unwrap_or(kind);
                    eat_trivia(
                        &mut builder,
                        &mut raw_idx,
                        &mut byte_offset,
                        is_item_kind(outermost),
                    );
                } else {
                    started_root = true;
                }
                for k in kinds.into_iter().rev() {
                    builder.start_node(k.into());
                }
            }
            Event::Token => {
                if let Some(&target_raw) = non_trivia.get(non_trivia_cursor) {
                    while raw_idx < target_raw {
                        let tok = tokens[raw_idx];
                        let len = usize::from(tok.len);
                        builder.token(tok.kind.into(), &source[byte_offset..byte_offset + len]);
                        byte_offset += len;
                        raw_idx += 1;
                    }
                    let tok = tokens[raw_idx];
                    let len = usize::from(tok.len);
                    builder.token(tok.kind.into(), &source[byte_offset..byte_offset + len]);
                    byte_offset += len;
                    raw_idx += 1;
                    non_trivia_cursor += 1;
                }
            }
            Event::Finish => {
                // Before closing the root SOURCE_FILE, flush all remaining trailing tokens/trivia
                if idx + 1 == events.len() {
                    while raw_idx < tokens.len() {
                        let tok = tokens[raw_idx];
                        let len = usize::from(tok.len);
                        builder.token(tok.kind.into(), &source[byte_offset..byte_offset + len]);
                        byte_offset += len;
                        raw_idx += 1;
                    }
                }
                builder.finish_node();
            }
            Event::Tombstone => {}
        }
    }

    builder.finish()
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

    proptest! {
        #[test]
        fn lossless_round_trip_on_arbitrary_utf8(input in ".*") {
            let parsed = parse(FileId::new(0), &input);
            prop_assert_eq!(parsed.syntax().text().to_string(), input);
        }
    }
}
