# 全体アーキテクチャ・技術選定

本ドキュメントは、Yuzu コンパイラの全体パイプライン・中間表現（IR）階層・技術選定・およびアーキテクチャ上の設計根拠を定義します。

---

## 1. アーキテクチャ設計原則

1. **フェーズ別の厳格な Cargo マルチクレート分割（Strict DAG）**:
   - 各フェーズを独立したクレートへ分離し、依存方向を一方向 DAG に強制する（`cargo xtask arch-check` で検証）。
   - `rowan` は `yuzu_syntax`、`ariadne` は `yuzu_cli` に封じ込め、外部型を他クレートの公開 API へ漏らさない。
   - **設計根拠**: 単一クレートの `pub(crate)` では下流から上流内部への参照を物理的に防ぎにくく密結合しやすい。また、初期段階から `salsa` 等の増分計算フレームワークへ全 IR を密結合させると型システム・Comptime の保守性を損なうため、純粋なフェーズ別クレート境界を基盤としている。
2. **不変データと決定性（Determinism）**:
   - IR は `la-arena` のアリーナと 4 バイト `Copy` ID で保持し、コレクションは挿入順決定的な `yuzu_base::FxIndexMap` / `FxIndexSet`（`indexmap` + `rustc-hash`）を使用する。
   - 同一入力に対して、診断順序・エラー内容・出力 `.mjs` は常にビット単位で同一となる。
3. **エラー回復と毒伝播防止（Error Poisoning）**:
   - `yuzu_hir`（`Expr::Missing`, `TypeExpr::Error`, `Res::Error`）および `yuzu_ty`（`TyKind::Error`, `RowTail::Error`）でエラーセンチネルを統一し、`unify(Error, _)` / `unify(_, Error)` を無音吸収して連鎖エラーを抑止する。
   - 構文エラーがあっても名前解決・型検査を可能な範囲で継続し、いずれかのフェーズで `Severity::Error` が 1 件以上ある場合のみコード生成を抑止する。
4. **循環インポート禁止の活用**:
   - ファイル間循環インポートを禁止する仕様（[`language-spec.md` §6.3](../spec/language-spec.md)）により、モジュール依存グラフは常に DAG となる。循環検出時はサイクルに関与するモジュール群の型検査をスキップし、循環パスを診断する。

---

## 2. コンパイルパイプライン

Yuzu では `comptime T: type` の特殊化が `Throw`/`Ask` エフェクト推論に影響するため、単純な直列バッチではなく、**モジュール DAG トポロジカル順の実行** と **型検査（`yuzu_ty`）↔ Comptime（`yuzu_comptime`）のオンデマンド協調（`trait ComptimeEngine` による DIP）** を採用しています。

```mermaid
flowchart TD
    Src[".yuzu ソースファイル + yuzu.json"] --> LexParse["1. Lexer & Parser (yuzu_syntax)"]
    LexParse --> CST["Lossless CST (rowan)"]
    CST --> Lower["2. HIR Lowering (yuzu_hir)"]
    Lower --> HIR["Module HIR (la-arena) + SourceMap"]
    HIR --> ModGraph["3. モジュールグラフ構築 & 循環検査 (yuzu_resolve)"]
    ModGraph -->|"DAG トポロジカル順"| NameRes["4. 名前解決 & 可視性検査 (yuzu_resolve)"]
    NameRes --> ResolvedHIR["ResolvedProject"]

    ResolvedHIR --> TypeCheck["5. 型検査 & 行単一化 (yuzu_ty)"]
    TypeCheck <-->|"trait ComptimeEngine (DIP)"| Comptime["6. Comptime 評価 (yuzu_comptime)"]
    TypeCheck --> TIR["TirProject (Typed & Specialized IR)"]

    TIR --> Analysis["7. 静的検証 & 決定木構築 (yuzu_analysis)"]
    Analysis --> VerifiedTIR["検証済み TIR + DecisionTree"]

    VerifiedTIR --> JsLower["8. JS ローワリング & 衛生化 (yuzu_js)"]
    JsLower --> JsAST["JsModule (ESM AST)"]
    JsAST --> Emit["9. コード出力 (yuzu_js / yuzu_driver)"]
    Emit --> Out[".mjs + _std/*.mjs"]

    LexParse -.-> Diag["診断収集 (yuzu_diagnostics)"]
    Lower -.-> Diag
    NameRes -.-> Diag
    TypeCheck -.-> Diag
    Comptime -.-> Diag
    Analysis -.-> Diag
```

---

## 3. 中間表現（IR）の階層

各 IR は特定の複雑さを消去し、下流へ明確な不変条件（Invariant）を保証します。

| IR 層 | クレート | 主なデータ構造 | この層で解決・消去されること | 下流に保証する不変条件 |
| :--- | :--- | :--- | :--- | :--- |
| **1. CST** | `yuzu_syntax` | `rowan::GreenNode` / `SyntaxNode` | トークン列からの構文構造復元、エラー回復、空白・コメント保持 | 任意入力に対してパニックせず、`tree.text() == source` が常に成立 |
| **2. HIR** | `yuzu_hir` | `Arena<Expr>`, `Arena<Pat>`, `Arena<TypeExpr>`, `SourceMap` | `\|>` 脱糖、暗黙 `-> Unit`、`use` 構造化、識別子の `Res` 解決 | 構文糖衣・空白・コメントが消去され、識別子が `DefId`/`LocalId` に紐づく |
| **3. TIR** | `yuzu_ty` | `TirProject`, `TirModule`, `TirExpr`, `TyId`, `EffectRow` | 行多相単一化、`comptime` 評価・特殊化、演算子解決、不透明型境界検査、エフェクト ABI 適合 | 未解決型変数が存在せず、全 `comptime` が展開済み。網羅性・エフェクト・`await` が検証済み |
| **4. JS IR** | `yuzu_js` | `JsModule`, `JsStmt`, `JsExpr` | 型・不透明型の完全消去、パターン決定木変換、式指向ブロックの文展開、`Ask`/`Throw`/`async`/`extern` 変換、予約語衛生化 | 構文的に妥当な ES Module であり、JS 予約語衝突や優先順位ミスが構造上起きない |

### SSA ベースの MIR を置かない理由
- ターゲットは機械語ではなく高水準な ES Modules（JavaScript）であり、メモリレイアウト計算・レジスタ割当・借用検査を持たない。
- Maranget 網羅性検査・決定木構築・定数循環検査は TIR を直接走査するだけで簡潔に実装でき、不要な最適化／再構造化層を省くことで生成 JS の人間可読性とコンパイラ保守性を両立できる。

---

## 4. 技術選定と依存方針

### 実装基盤
- **実装言語**: Rust（Edition 2024、`rust-toolchain.toml` でツールチェーン固定）
- **実行検証環境**: Node.js LTS（ネイティブ ESM `.mjs`、`--unhandled-rejections=throw`）

### 主要依存クレートと設計根拠

| 用途 | 選定 | 選定理由 | 不採用とした代替案と理由 |
| :--- | :--- | :--- | :--- |
| **アリーナ ID** | `la-arena` | ゼロ依存・軽量。4 バイト `Copy` の `Idx<T>` とサイドテーブル `ArenaMap` で IR を汚染せず属性を付与できる。 | `bumpalo`（ライフタイム伝播）、`slotmap`（世代削除が不要） |
| **決定的マップ / 集合** | `indexmap` + `rustc-hash` | 挿入順を保持しつつ整数 ID・`Symbol` を高速ハッシュ化。`yuzu_base::FxIndexMap` / `FxIndexSet` に集約。 | `std::collections::HashMap`（ランダムシードによる非決定性） |
| **文字列インターニング** | 独自 `Interner`（`yuzu_base::symbol`） | 外部依存なしでグローバル状態を持たず、`Symbol(u32)` の決定的な割り当てとテスト分離を両立。 | `ustr`（グローバル静的キャッシュ） |
| **テキスト位置・範囲** | `text-size` | `rowan` と共通の UTF-8 バイトオフセット（4 バイト `Copy`）。 | `(usize, usize)` タプル |
| **任意精度整数** | `num-bigint` | `BigInt` リテラルと CTFE 演算を JS `BigInt` 意味論へ厳密一致させるため。 | 独自実装 |
| **構文木（CST）** | `rowan`（`yuzu_syntax` のみ） | 空白・コメント・`///`・不正トークンを完全保持する Lossless Green/Red Tree。 | 生 AST（コメント保持が破綻しやすい）、`tree-sitter`（C 依存） |
| **Lexer / Parser** | 手書き Lexer + 再帰下降 / Pratt パーサ | ネストブロックコメント・先読み曖昧構文・丁寧なエラー回復を簡潔かつ明快に制御できる。 | `lalrpop` / `pest` / `chumsky` |
| **単一化・モジュール DAG** | 独自実装（`yuzu_ty`, `yuzu_resolve`） | Lacks 制約マージ・共帰納展開・スパン付き循環パス報告などドメイン固有要件を直接表現できる。 | `ena` / `petgraph` |
| **診断モデル・表示** | 独自 `yuzu_diagnostics` + `ariadne`（`yuzu_cli` のみ） | コンパイラ内部を表示層から分離し、端末表示と JSON 出力を両立。 | `miette` の全クレート埋め込み |
| **CLI / 設定 / JSON** | `clap` (derive), `serde` + `serde_json` | サブコマンド（`check`, `build`, `run`, `explain`）、`yuzu.json`、`--message-format json` で共用。 | 手書きパーサ |
| **アプリ層エラー** | `thiserror`（ライブラリ I/O）, `anyhow`（`yuzu_cli` のみ） | 言語エラーはすべて `yuzu_diagnostics::Diagnostic` に統一し、I/O・CLI エラーのみ分離。 | 全エラーの `anyhow` 統合 |
| **プロパティテスト** | `proptest` | Lossless CST ラウンドトリップや代数的不変条件の自動検証。 | 手書きテストのみ |

### ワークスペース依存・安全性規約
- 外部クレートのバージョンはルート `Cargo.toml` の `[workspace.dependencies]` で一元管理する。
- `[workspace.lints]` と `clippy.toml` により `#![forbid(unsafe_code)]`、`unwrap_used`/`expect_used` 禁止（テスト除く）、`std::collections::HashMap`/`HashSet` 直接使用禁止、`print_stdout`/`print_stderr` 禁止（`yuzu_cli` 除く）を強制する。
