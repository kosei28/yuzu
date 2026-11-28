# 全体アーキテクチャ

本ドキュメントは、Yuzu コンパイラの全体構成・コンパイルパイプライン・中間表現（IR）の階層・保守性を支える設計不変条件を定義します。

## 1. アーキテクチャ設計目標

Yuzu コンパイラは「最短で動くプロトタイプ」ではなく、**数年単位で言語仕様とツールチェーンを進化させられる保守性**を最優先に設計します。

1. **責務の単一化と一方向依存（Strict DAG）**:
   - 各フェーズを独立した Cargo クレートに分離し、依存関係を厳格な非循環グラフ（DAG）に保つ。
   - 下流クレート（例：JS コード生成）が上流の構文詳細（CST）や型推論アルゴリズムの内部状態に直接依存することをコンパイル時に禁止する。
2. **仕様特性の最大限の活用**:
   - Yuzu はファイル間の循環参照を禁止しているため（[`language-spec.md` §6.3](../spec/language-spec.md)）、モジュール依存グラフは常に **DAG** になる。
   - この性質を活かし、**モジュール単位の公開インターフェース要約（`ModuleInterface`）**による分割コンパイル・増分キャッシュ・並列ビルドを自然に実現する。
3. **不変データと決定性（Determinism）**:
   - すべての IR はイミュータブルなアリーナ（`la-arena`）で保持し、ハッシュマップには順序決定的な `IndexMap` を使用する。
   - 同一入力に対して、診断メッセージの順序・エラー内容・生成される `.mjs` ファイルは常にビット単位で同一とする。
4. **エラー回復と IDE / ツール拡張性**:
   - 字句・構文・名前解決・型検査のすべてでエラー回復（Error Recovery / `Ty::Error` 毒伝播防止）を行い、1 回の実行で複数の意味のある診断を返す。
   - Lossless CST と純粋な診断データモデルを採用し、将来の `yuzu fmt`・`yuzu doc`・`yuzu-lsp` がコンパイラコアをそのまま再利用できる構造とする。

---

## 2. コンパイルパイプライン全体像

Yuzu の最大の特徴の 1 つは、**`comptime T: type` の特殊化が型・エフェクト推論に影響する**点です（例：`Json::decode<CreateOrderInput>(rawBody)` は、`CreateOrderInput` に含まれる不透明型 `Email::T` の `parseJson` が送出する `Throw<[#InvalidEmail(String)]>` を呼び出し元の `try ... catch` に伝播する）。

そのため、単純な直列バッチ（全型検査 → 全 comptime 展開）ではなく、**「モジュール DAG トポロジカル順の実行」＋「型検査と Comptime 特殊化の協調（オンデマンド特殊化）」**を採用します（詳細は [ADR-0004](../adr/0004-interleaved-comptime-specialization.md)）。

```mermaid
flowchart TD
    Src[".yuzu ソースファイル + yuzu.json"] --> LexParse["1. Lexer & Parser (yuzu_syntax)"]
    LexParse --> CST["Lossless CST (rowan) + Typed AST View"]
    CST --> Lower["2. HIR Lowering (yuzu_hir)"]
    Lower --> HIR["Module HIR (la-arena) + SourceMap"]
    HIR --> ModGraph["3. モジュールグラフ構築 & 循環検査 (yuzu_resolve)"]
    ModGraph -->|"DAG トポロジカル順"| NameRes["4. 名前解決 & 可視性検査 (yuzu_resolve)"]
    NameRes --> ResolvedHIR["Resolved HIR + ModuleInterface(Signature)"]

    ResolvedHIR --> TypeCheck["5. 型検査 & 行単一化 (yuzu_ty)"]
    TypeCheck <-->|"comptime fn 評価 / comptime T: type 特殊化"| Comptime["6. Comptime 評価 & 特殊化 (yuzu_comptime)"]
    TypeCheck --> TIR["Typed & Specialized IR (TIR)"]

    TIR --> Analysis["7. 静的検証パス (yuzu_analysis)"]
    Analysis -->|"網羅性 / Task Must-Use / detach / await"| VerifiedTIR["Verified TIR + Pattern Decision Trees"]

    VerifiedTIR --> JsLower["8. JS ローワリング & 衛生化 (yuzu_js)"]
    JsLower --> JsAST["JS IR (ESM AST)"]
    JsAST --> Emit["9. コード出力 & Source Map (yuzu_js)"]
    Emit --> Out[".mjs + .mjs.map + _std/*.mjs"]

    LexParse -.-> Diag["診断収集 (yuzu_diagnostics)"]
    Lower -.-> Diag
    NameRes -.-> Diag
    TypeCheck -.-> Diag
    Comptime -.-> Diag
    Analysis -.-> Diag
```

---

## 3. 中間表現（IR）の階層設計

保守性の高いコンパイラにおいて、各 IR は**「特定の複雑さを完全に消去し、下流に明確な不変条件（Invariant）を保証する境界」**として設計します。Yuzu では 4 段階の IR を採用します。

| IR 層 | クレート | 主なデータ構造 | この層で解決・消去されること | 下流に保証する不変条件 |
| :--- | :--- | :--- | :--- | :--- |
| **1. CST / AST** | `yuzu_syntax` | `rowan::GreenNode` / `SyntaxNode` + Typed AST ラッパ | トークン列からの構文構造復元、エラー回復、コメント・空白の完全保持 | 任意入力に対してパニックせず、`tree.text() == source` が常に成立 |
| **2. HIR** | `yuzu_hir` | `Arena<Expr>`, `Arena<Pat>`, `Arena<TypeExpr>`, `SourceMap` | `\|>` 脱糖、レコード省略記法、暗黙 `-> Unit`、`use` ツリー平坦化、識別子の `Res` 解決 | 構文糖衣・空白・コメントが消去され、すべての識別子が定義元 `DefId`/`LocalId` に紐づく |
| **3. TIR** | `yuzu_ty` | `TirModule`, `TirBody`, `Ty`, `EffectRow`, `SpecializedFn` | 行多相単一化、`comptime` 評価・特殊化、演算子多重定義解決、不透明型境界検査、エフェクト ABI 適合 | 未解決型変数 `?T` が存在しない。全 `comptime` が展開済み。網羅性・`Task` Must-Use・`detach` が検証済み |
| **4. JS IR** | `yuzu_js` | `JsModule`, `JsStmt`, `JsExpr`, `JsIdent` | 型・不透明型の完全消去、パターン決定木変換、式指向ブロックの文展開、`Ask`/`Throw`/`extern` 変換、JS 予約語エスケープ | 構文的に妥当な ES Module であり、JS 予約語衝突や括弧優先順位ミスが構造上起きない |

### なぜ LLVM/rustc のような SSA ベースの MIR を置かないのか？

- Yuzu のターゲットは機械語ではなく高水準な **ES Modules（JavaScript）** であり、メモリレイアウト計算・レジスタ割当・借用検査（ライフタイム解析）を持たない。
- 制御フロー解析が必要なのは **「`Task<T, E>` の Must-Use 解析」** と **「到達不能コード警告」** に限られるため、TIR から読み取り専用の軽量 CFG（`yuzu_analysis::cfg`）をオンデマンド構築するだけで十分である。
- 不要な IR 層（SSA 構築・最適化パス・再構造化デコンパイラ）を省くことで、生成 JS の人間可読性を高めつつコンパイラのコード量と保守コストを大幅に抑える。

---

## 4. クエリ指向・増分対応ドライバ設計（`yuzu_driver`）

コンパイラの各フェーズを統括する `yuzu_driver` は、将来的なウォッチビルド・LSP 対応を見据え、**クエリ境界を明確に分離した `CompilerDb`（Facade）**として設計します（[ADR-0001](../adr/0001-multi-crate-query-ready-architecture.md)）。

### モジュール単位のインターフェース分離（`ModuleInterface`）

各ファイル（モジュール）をコンパイルすると、外部モジュールから参照される情報だけを抽出した `ModuleInterface` が生成されます。

```rust
pub struct ModuleInterface {
    pub module_id: ModuleId,
    /// `pub` / `pub use` で公開された名前 → 定義元（他ファイル再公開を含む）
    pub exports: IndexMap<Symbol, ExportEntry>,
    /// 公開型・不透明型の定義（不透明型の基底型は定義元 ModuleId と共に保持）
    pub types: IndexMap<TypeDefId, PublicTypeDef>,
    /// 公開関数の型・エフェクトシグネチャ
    pub fn_signatures: IndexMap<FnDefId, FnSignature>,
    /// `comptime fn` および `comptime T: type` 関数のテンプレート HIR（呼び出し元での評価・特殊化用）
    pub comptime_templates: IndexMap<FnDefId, ComptimeTemplate>,
    /// `pub const` の評価済み定数値
    pub const_values: IndexMap<ConstDefId, ComptimeValue>,
    /// インターフェースのコンテンツハッシュ（増分キャッシュの早期打ち切り用）
    pub interface_hash: ContentHash,
}
```

### 保守性・性能上のメリット

- **早期打ち切り（Early Cutoff）**: モジュール `A.yuzu` の関数本体だけを修正した場合、`A` の `interface_hash` が変わらなければ、`A` に依存するすべてのモジュールは再型検査・再コード生成をスキップできる。
- **Comptime の自然なモジュール横断**: `std:json` やユーザー定義モジュールの `comptime fn` / `comptime T: type` 関数は `comptime_templates` 経由で呼び出し元に供給されるため、1 ファイル 1 モジュールの原則を崩さずにモジュール横断の型リフレクション特殊化を実現できる。
- **並列化容易性**: DAG の同一トポロジカル層（依存関係のない複数ファイル）は `rayon` により安全に並列処理できる。

---

## 5. エラー回復と「毒（Error Poisoning）」の設計規約

保守性の低いコンパイラでは、1 つの型エラーが連鎖して 50 件の無意味な二次エラーを生みます。Yuzu では全フェーズで以下を徹底します。

1. **Sentinel 値の統一**:
   - `yuzu_hir`: `Expr::Missing`, `TypeExpr::Error`, `Res::Error`
   - `yuzu_ty`: `Ty::Error`, `RowTail::Error`
2. **Error 吸収規則**:
   - `unify(Ty::Error, _)` および `unify(_, Ty::Error)` は常に成功（無音）とし、連鎖エラーを出さない。
   - `Res::Error` に対するフィールド参照や関数呼び出しも `Ty::Error` を返し、追加診断を抑止する。
3. **フェーズ継続方針**:
   - 構文エラーがあるファイルでも HIR ローワリング・名前解決・可能な範囲の型検査を継続する（ただしコード生成は、いずれかのフェーズで `Severity::Error` が 1 件以上ある場合は実行しない）。
   - 循環インポートが検出された場合は、サイクルに関与するモジュール群の型検査をスキップし、正確な循環パス（`A.yuzu -> B.yuzu -> A.yuzu`）を診断して安全に終了する。

---

## 6. 段階的実装マイルストーン（ロードマップ指針）

保守性を優先し、各マイルストーンで**「エンドツーエンドで Node.js 実行テストまで通る垂直スライス」**を維持しながら段階的に構築します。

| フェーズ | 到達目標 | 検証内容 |
| :--- | :--- | :--- |
| **M0: 基盤整備** | Workspace、`yuzu_base`、`yuzu_diagnostics`、CI、Snapshot/UI テストハーネス | `cargo test` / `clippy` / 診断出力スナップショット |
| **M1: コア言語最小縦貫** | Lexer/Parser (CST)、HIR、単一ファイル名前解決、プリミティブ・関数・レコード・制御構文の型検査、JS 生成 | 簡単な `.yuzu` → `.mjs` → `node` 実行成功 |
| **M2: 行多相・多相バリアント・不透明型** | Rémy 行単一化（Lacks 制約）、多相バリアント、Maranget 網羅性検査 & Row Narrowing、`opaque type`、複数ファイル DAG モジュール解決 | 複数ファイルプロジェクト・不透明型境界・網羅性エラーの UI/E2E テスト |
| **M3: エフェクト & 非同期** | `Ask`/`Throw` 合成・消去、`provide`/`try-catch`、`async`/`await`/`Task`/`detach`、`Task` Must-Use 解析、`extern` FFI | `node --unhandled-rejections=throw` での並行タスク・早期失敗・FFI 例外変換テスト |
| **M4: Comptime & 標準ライブラリ** | CTFE 燃料制インタプリタ、`comptime fn`、`Compile::error`、`comptime T: type` 特殊化、`std:core`/`std:async`/`std:ffi`/`std:json` | 仕様書 §10 の完全なサンプルプログラムがそのままコンパイル・実行通過 |
| **M5: 開発体験の深化** | Source Map v3、増分キャッシュ、並列ビルド、`yuzu fmt` 基盤、LSP 調査/プロトタイプ | 実プロジェクト規模でのビルド性能・スタックトレース復元・フォーマット冪等性検証 |
