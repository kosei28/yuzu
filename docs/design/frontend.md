# フロントエンド設計（Lexer / Parser / HIR / 名前解決）

本ドキュメントは、ソーステキスト（`.yuzu`）から名前解決済み HIR とモジュールグラフを構築するフロントエンド群（`yuzu_syntax`, `yuzu_hir`, `yuzu_resolve`）の詳細設計を定義します。  
対応仕様：[`language-spec.md` §2, §4, §6, §11](../spec/language-spec.md)

---

## 1. 字句解析（`yuzu_syntax::lexer`）

### 設計原則
- 入力 `&str` に対して 1 パス・ゼロコピー（`Token { kind: SyntaxKind, len: TextSize }` のみ出力）で動作する。
- **空白・改行・コメントを破棄せずトークン（Trivia）として保持**し、Lossless CST へそのまま流し込む。
- 不正文字や未終端文字列・未終端コメントに遭遇してもパニックせず、`SyntaxKind::Error` トークンと診断イベントを発行して継続する。

### 固有トークン規則

| トークン種別 | 規則・エッジケース処理 |
| :--- | :--- |
| **行コメント / Doc コメント** | `///`（かつ 4 文字目が `/` でない）は `DOC_COMMENT`。`//` や `////...` は通常の `LINE_COMMENT`。 |
| **ブロックコメント** | `/*` 〜 `*/` をネスト深度カウンタ（`depth: u32`）で追跡。EOF 到達時に `depth > 0` なら未終端エラー診断を出す。 |
| **予約語と識別子** | `[A-Za-z_][A-Za-z0-9_]*` を読み取り、仕様 §2.2 の 31 予約語テーブルで完全一致判定。 |
| **バリアントタグ** | `#` 直後に `[A-Za-z_][A-Za-z0-9_]*` が続く場合、単一トークン `VARIANT_TAG`（例：`#Some`）とする。`#` 単独や空白後続は字句エラー。 |
| **数値リテラル** | ・整数：`0x[0-9a-fA-F_]+`, `[0-9][0-9_]*` → `INT_LIT`<br>・`BigInt`：整数直後に `n` → `BIGINT_LIT`<br>・浮動小数：`[0-9][0-9_]*\.[0-9][0-9_]*([eE][+-]?[0-9_]+)?` または `[0-9][0-9_]*[eE][+-]?[0-9_]+` → `FLOAT_LIT`<br>※ `1.toString()` 等との誤認を避けるため、`.` の直後が数字の場合のみ小数点として消費する。 |
| **文字列リテラル** | `"` で囲まれた UTF-8 文字列。エスケープ `\n`, `\r`, `\t`, `\0`, `\\`, `\"`, `\u{...}`（ASCII 16 進数字のみ許可）を検証（構文木では生テキストを保持し、デコードと不正エスケープ検証は HIR ローワリング時に行う）。 |
| **記号・演算子** | `...`（スプレッド）, `..`（行変数・パターン残余）, `::`, `->`, `=>`, `\|>`, `++`, `==`, `!=`, `<=`, `>=`, `&&`, `\|\|` を最長一致で切り出す。 |

> **安全整数範囲の検査**: `INT_LIT` の値解析は HIR ローワリング時に行い、単項 `-` との組み合わせを考慮したうえで `-(2^53 - 1) <= v <= (2^53 - 1)` を検証する。

---

## 2. 構文解析と Lossless CST（`yuzu_syntax::parser`）

### イベント駆動パーサ + `rowan` 構成（設計根拠）
`rust-analyzer` と同じ **Event-based Parser** と **`rowan` Lossless CST + `la-arena` HIR の二層構成** を採用します。

- **手書き Lexer / 再帰下降 + Pratt パーサを選ぶ理由**: ネスト可能なブロックコメントや `f<T>(x)` vs 比較式の先読み曖昧構文、質の高いエラー回復はパーサジェネレータ（`lalrpop` / `pest` / `chumsky`）より明快に記述・保守できる。
- **`rowan` CST を `yuzu_syntax` に封じ込め、下流を `la-arena` HIR に分離する理由**: CST で空白・コメント・`///` を完全保持（`parse(s).text() == s`）しつつ、意味解析以降を構文糖衣のない 4 バイト `Idx<T>` HIR にすることで、型チェッカの可読性とツール拡張性を両立する。

```text
Token Stream ──▶ Parser (Vec<Event>) ──▶ TreeSink (Trivia 付与 + GreenNodeBuilder) ──▶ SyntaxNode (rowan)
                                                                                         │
                                                                                         ▼
                                                                             yuzu_syntax::ast (AstNode)
```

- パーサ本体は `Trivia`（空白・通常コメント）を自動的に読み飛ばし、`StartNode` / `Token` / `FinishNode` / `Error` イベント列のみを生成する。`Marker` はデバッグビルドで drop bomb として未完了・未破棄のノード開始を検出する。
- `TreeSink` が `GreenNode` 構築時に Trivia を適切なノード境界に再接続し、元のソースと完全一致する Lossless CST を構築する。
- `///` ドキュメントコメントは直後の `Item` ノードの先頭子要素として取り込む。
- 位置依存の曖昧さを避けるため、関数型の引数リストは `FN_PARAM_TYPES`、マッチ腕のガード式は `MATCH_GUARD` として独立した CST ノードに包む。
- `yuzu_syntax::ast` モジュール群（`items`, `types`, `exprs`, `stmts`, `pats`）は `AstNode` トレイトと型付きスロットアクセサを提供し、`yuzu_hir` 側が生の `rowan` ノード列を位置ベースで走査しない構造を維持する。

### 式の優先順位（Pratt Parsing）
仕様 §4.1 の 9 段階優先順位をそのまま Binding Power テーブルへ写像します。

| 優先順位 | 演算子 | 結合性 | Left BP | Right BP |
| :--- | :--- | :--- | :---: | :---: |
| 9 | `\|>` | 左 | 10 | 11 |
| 8 | `\|\|` | 左 | 20 | 21 |
| 7 | `&&` | 左 | 30 | 31 |
| 6 | `==`, `!=` | 非結合（※連鎖は構文エラー） | 40 | 41 |
| 5 | `<`, `<=`, `>`, `>=` | 非結合（※連鎖は構文エラー） | 50 | 51 |
| 4 | `+`, `-`, `++` | 左 | 60 | 61 |
| 3 | `*`, `/` | 左 | 70 | 71 |
| 2 | `!`, `-`, `await`（前置単項） | 右 | — | 80 |
| 1 | `.field`, `(args)`, `<TypeArgs>(args)`（後置） | 左 | 90 | — |

> **非結合演算子の扱い**: `a == b == c` や `a < b < c` は、`a == b` を構文木として解析しつつ、直後に同階層の比較演算子が続いた場合に「比較演算子は連鎖できません（括弧で明示するか `&&` を使用してください）」と明確な構文エラーを出す。

### 曖昧構文の決定的な先読み規則

Yuzu には LR パーサが苦手とする 4 つの局所曖昧性があるため、トークン先読み（Checkpointing / Lookahead）規則を明文化します。

1. **型引数付き関数呼び出し `f<T, U>(x)` vs 比較式 `f < T`**:
   - 後置位置で `<` に遭遇した場合、軽量な投機的スキャナ `is_type_arg_list_before_call()` を走らせる。
   - `<` の前や `>` と `(` の間に空白等の Trivia が入らず、空リスト `<>` でないこと、かつネストした `<...>`, `(...)`, `{...}`, `[...]` の対応先 `>` の直後が `(` である場合のみ `CallExpr` の型引数リストとして解析する。そうでなければ比較演算子 `<` として Pratt ループへ戻す。なお型位置・宣言位置の空 `<>` および空バリアント型 `[]`/`[|]`・末尾 `|` は構文エラー（`E0104`）とする。
2. **クロージャ `(x, y) => expr` / `(x: Int) -> Int { ... }` vs タプル/括弧式 `(x, y)`**:
   - `(` 開始時、対応する `)` の直後が `=>`・`->`・`{` のいずれかであれば `ClosureExpr` 候補として解析する。`async (` は無条件で `ClosureExpr`。
   - `ExprRestrictions` により、`if` / `while` / `for` / `match` / `provide` ヘッダ部では無注釈ブロッククロージャ `(x) { ... }` を抑止しつつ型注釈付き `(x: T) { ... }` や `(...) -> T { ... }` を許容し、`match` / `catch` ガード部ではトップレベルの `=>` クロージャを抑止する。
3. **レコードリテラル `{ a: 1, b }` vs ブロック式 `{ let x = 1; x }`**:
   - 式位置での `{` 直後を先読みする：
     - `{}`（空） → 空レコードリテラル（型 `{}`）
     - `{ ...` → スプレッド付きレコードリテラル
     - `{ Ident :` または `{ Ident ,` → レコードリテラル（1 フィールド短縮レコードの明示形は `{ x, }`）
     - 上記以外（`{ x }` を含む） → 構文上は `BlockExpr` とし、型検査時に期待型が 1 フィールド閉レコード `{ x: T }` である値位置では短縮レコードリテラルとして解決する
4. **再代入文 `x = expr;` vs 式文 `expr;` およびブロック様文の境界**:
   - `Stmt` 先頭が `Ident` に続いて `=`（`==` ではない）の場合、`AssignStmt` として解析する。
   - 文位置の式解析（`parse_stmt_expr`）では、ブロック様一次式（`{ ... }`, `if`, `match`, `try`, `provide`）の直後で式解析を打ち切り、後続の二項・パイプ演算子と結合させない（演算を続ける場合は括弧または `let` 束縛を用いる）。

### エラー回復戦略
- **Item レベル同期点**: `pub`, `mod`, `type`, `opaque`, `const`, `fn`, `async`, `comptime`, `from`, `use`, `extern`, `}`
- **Stmt レベル同期点**: `;`, `}`, `let`, `const`, `for`, `while`, `return`, `throw`, `break`, `continue`
- **区切りリスト（引数・フィールド・要素）**: 要素パース失敗時は次の `,` または閉じ括弧までスキップして `Error` ノードで包み、残りの要素を継続解析する。

---

## 3. HIR と AST → HIR ローワリング（`yuzu_hir`）

CST はツール向けには最適ですが、型検査や Comptime で直接扱うには冗長です。`yuzu_hir` で純粋な意味構造（HIR）へ変換します。

### アリーナ設計と SourceMap

```rust
pub struct ModuleHir {
    pub file: FileId,
    pub root_items: Vec<ItemId>,
    pub root_stmts: Vec<StmtId>,
    pub items: Arena<Item>,
    pub exprs: Arena<Expr>,
    pub stmts: Arena<Stmt>,
    pub pats: Arena<Pat>,
    pub types: Arena<TypeExpr>,
    pub row_uses: Arena<RowUse>,
    pub source_map: HirSourceMap,
}

pub enum ExprOrigin {
    Direct(TextRange),
    /// `lhs |> f(args)` から脱糖された呼び出し（診断時に元のパイプ位置を指せる）
    DesugaredPipe { pipe_range: TextRange, callee_range: TextRange },
    /// `{ x, }` から脱糖されたフィールド値
    RecordShorthand(TextRange),
    /// 省略された `-> Unit`
    ImplicitUnit(TextRange),
}
```

- 宣言名や引数名などの識別子は `Option<Symbol>` として保持し、構文エラー回復時にダミー文字列センチネル（`"_error"` 等）を生成しない。
- `FnDecl` と `ExternFnDecl` のシグネチャ部（ジェネリクス・引数・戻り値型・エフェクト行）は `FnSig` として共有する。
- `UseDecl` の参照元モジュール指定子は `Option<ImportSource>`（指定子文字列とテキスト範囲の組）として保持する。
- 行変数参照（`..R`）は `row_uses: Arena<RowUse>` に各出現の `Symbol` と `TextRange` を格納して `RowUseId` を付与し、`yuzu_resolve::ResolvedFile::row_uses: FxIndexMap<RowUseId, TypeParamId>` と `yuzu_ty` が単一のキーで参照する。
- ローワリング実装は `yuzu_hir::lower` の責務別サブモジュール（`item`, `ty`, `expr`, `stmt`, `pat`, `literal`）へ分割し、`yuzu_syntax::ast` の型付きアクセサ経由で変換する。

### HIR ローワリングで行う脱糖（構文糖衣のみ）
1. **パイプ演算子**: 右辺は必ず呼び出し形 `PipeTarget` とし（括弧なしの `x |> f` は構文エラー）、`x |> f(a, b)` → `Call { callee: f, args: [x, a, b] }`、`x |> f()` → `Call { callee: f, args: [x] }` へ統一脱糖する（`ExprOrigin::DesugaredPipe` を記録）。
2. **レコード短縮記法**: `{ id, count }` → `{ id: Path(id), count: Path(count) }`。
3. **省略された戻り値型**: `->` を省略した `fn f(x: Int) { ... }` は戻り値型 `TypeExpr::Unit` を補完する。一方、`->` が明記されているのに戻り値型が欠落・不正な場合は連鎖型エラーを防ぐため `TypeExpr::Error` を生成する。
4. **`use` ツリー平坦化**: `from "#/a.yuzu" use Token::{Claims, verify as v};` および `use internalId::{...};`（`UseDecl = [ "from" StringLit ] "use" UseTree ";"`）を個別の `ImportBinding` リストへ展開し、名前解決を単純化。
5. **数値・文字列リテラルの検証と正規化**: エスケープ解決、アンダースコア除去、`Int` の安全整数範囲検査（単項 `-` 付きリテラルを特別扱いして `-9007199254740991` を正しく受理）。
6. **Doc コメントのアイテム紐付け**: 宣言直前の `DOC_COMMENT` を収集し、`Item.docs: Vec<String>` として保持。

> **重要**: `match`, `try ... catch`, `provide`, `perform Ask()`, `comptime if/for`, `async`/`await` は HIR では脱糖せず**第一級ノードとして保持**する。型検査・網羅性検査・エラーメッセージの正確性を損なわないためである。

---

## 4. モジュールグラフと名前解決（`yuzu_resolve`）

### Phase 1: ファイル間モジュールグラフ構築（DAG 検証）

1. エントリーポイントまたは `yuzu.json` のソースルートから `from "<specifier>"` を収集し、プレフィックスで一意解決する（拡張子省略・ディレクトリ探索・空セグメント `//`・ステム無し `./.yuzu` / `./.mjs` は不可）：
   - `"./*.yuzu"`, `"../*.yuzu"` → 現在ファイルの親ディレクトリ基準で正規化（`.` / `..` 解決後、非空ステム + `.yuzu` 必須）。
   - `"#/*.yuzu"` → `yuzu.json` の `srcDir` 基準（既定値 `"src"`、`..` および空セグメント不可、非空ステム + `.yuzu` 必須）。
   - `"std:*"` → `yuzu_std` 組み込みモジュールテーブルから解決（不明な名前はエラー）。
   - `"npm:*"` → 外部パッケージノード（`extern` ブロックのみ許可。通常の `from "npm:..." use ...` は仕様 §6.3 に従いエラーとし、`extern` ブロックでの宣言を案内）。
2. DFS によりトポロジカルソートを実行し、**後退辺（循環参照 `A.yuzu -> B.yuzu -> A.yuzu`）を検出したら、循環に関与するすべての `from` 文のスパンを連鎖表示する診断エラー `E0201` を発行**する。

### Phase 2: 単一ファイル内のスコープ・可視性・名前解決

仕様 §6.1〜6.3 に基づく厳格な名前空間モデルを採用します。

- **単一モジュールスコープと局所テーブル**:
  - 同一モジュールスコープ内のすべてのアイテム宣言・`use` 束縛（`fn`, `extern fn`, `const`, `type`, `opaque type`, `extern type`, `mod`, `use`）は単一の `ScopeTable` に格納し、値・型・モジュールの種別を問わず同一スコープ内の重複名を `E0202` エラーとして検出する。
  - 関数・ブロック内のローカル変数および型・行パラメータはレキシカルテーブルで管理し、クロージャ引数の型注釈は引数束縛導入前の外側スコープで解決する。
- **インライン `mod` のレキシカルスコープ**:
  - 各 `mod Name { ... }` は親スコープへのリンク（`parent: Option<ScopeOwner>`）を持つ**通常のレキシカルスコープ**を形成する。
  - 外側のスコープで定義・`use` された識別子は、インライン `mod` 内部から直接参照可能（内側で同名定義がある場合は内側優先のシャドーイングとなる）。
  - 一方、モジュールの**外側から内側**への参照（`Email::...`）は `pub` が付与された要素のみを許可する。
  - `from` を伴わない `use`（例：`pub use internalId::{...};`, `pub use { RawId as UserId };`）は現在スコープを起点として不動点反復で解決し、同一またはより近いスコープに未解決の同名 `use` 束縛が存在する間は外側へのフォールバックを遅延して宣言順非依存性を保つ。
  - すべてのファイルの最外側親スコープとして組み込み `std:prelude` を自動導入する（型：`Unit`, `Never`, `Bool`, `Int`, `Float`, `BigInt`, `String`, `Array`, `Dict`, `Task`, `Option`, `Result`／値モジュール：`Int`, `String`, `Array`, `Dict`, および `comptime` 文脈限定の `Compile`）。
- **可視性（`pub` / `pub use`）と再公開**:
  - すべての宣言はデフォルトで非公開（定義モジュール内のみ可視）。
  - 親モジュールからは子 `mod` の `pub` 要素のみ参照可能。
  - `pub use` / `pub from ... use` はターゲットが可視である場合のみ許可し、非公開型を `pub fn` のシグネチャに露出する **Private-in-Public** を静的エラー（`E0208`）として検出する。
- **ワイルドカード禁止と単一ファイル衝突判定**:
  - `*` インポートが存在しないため、同一スコープ内の重複束縛はすべてそのファイルの解析だけで O(1) 判定できる。
- **シャドーイング規則**:
  - 同一ブロック内の `let` によるローカル変数のシャドーイングは許可（イミュータブル変換パターン `let x = parse(x);` が自然に書けるため）。
  - モジュールトップレベル宣言同士の重複名はエラー。

### 名前解決の出力とモジュール構成
`yuzu_resolve` は責務別に `def`（ID・`DefName`・`Res`・`ResolvedFile`）、`graph`（指定子分類・`is_valid_extern_specifier`・DAG トポロジカルソート）、`scope`（ユーザー定義と `std:*` インポートを単一テーブルに統合する `ScopeTable`）、`collect`（宣言収集と純粋結果型の不動点 `use` 解決）、`resolve`（式・型・行変数・ローカル変数解決）、`visibility`（公開到達性と `E0208` Private-in-Public 検証）へ分割します。型位置でモジュール型と同名のローカル変数がスコープにある場合は `type_local_candidates` へ候補を記録し、`yuzu_ty` がコンパイル時 `TypeVal` の有無で厳密に曖昧性解消します。

すべての `Path` に `Res` を付与します：

```rust
pub enum Res {
    Local(LocalId),
    Def(DefKind, DefId),        // FileMod, Mod, Fn, ExternFn, Const, TypeAlias, OpaqueType, ExternType
    TypeParam(TypeParamId),     // T, ..R, comptime T: type
    Prim(PrimTy),               // Unit, Never, Bool, Int, Float, BigInt, String, Array, Dict, Task, Option, Result
    StdType(StdBuiltinType),    // Unknown, Json::Value
    StdFn(StdBuiltinFn),        // Int::div, Array::get, Async::all, Type::*, Json::*, Compile::error 等
    Error,                      // エラー回復用センチネル
}
```
