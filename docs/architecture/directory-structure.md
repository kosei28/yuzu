# ディレクトリ構造とクレート依存規約

本ドキュメントは、Yuzu リポジトリ全体のディレクトリ構成、Cargo ワークスペースのクレート分割方針、および保守性を守るための依存グラフ規約を定義します。

## 1. リポジトリ全体のディレクトリ構成

```text
yuzu/
├── README.md                          # プロジェクト概要・エントリーポイント
├── AGENTS.md                          # AI エージェント行動契約（規約・検証コマンド・参照マップ）
├── CONTRIBUTING.md                    # コントリビューション入口（AI 駆動開発・Git 運用導線）
├── LICENSE-MIT                        # MIT ライセンス
├── LICENSE-APACHE                     # Apache License 2.0
├── .gitignore                         # ビルド成果物・未承認スナップショット・秘密情報除外
├── Cargo.toml                         # Cargo ワークスペース定義・共通依存・Clippy lint 規約
├── Cargo.lock                         # 依存バージョン固定
├── rust-toolchain.toml                # Rust ツールチェーン・コンポーネント固定
├── rustfmt.toml                       # フォーマット規約
├── clippy.toml                        # disallowed-types（HashMap 直接使用禁止等）
├── deny.toml                          # cargo-deny（ライセンス・重複依存・脆弱性検査）
├── .github/
│   ├── CODEOWNERS                     # Tier 3 保護パス（spec / CI / lint）の人間承認強制
│   ├── ISSUE_TEMPLATE/                # AI 実行可能 Issue テンプレート（task / decision / bug）
│   ├── pull_request_template.md       # 機械可読 PR テンプレート（Autonomy-Tier / Guardrail 確認）
│   └── workflows/
│       ├── ci.yml                     # fmt / clippy / arch-check / test / deny
│       ├── tier-gate.yml              # Conventional PR タイトル検証 / Tier 3 保護パス検知
│       └── issue-sync.yml             # 依存 Issue 自動アンブロック
├── docs/                              # 公式ドキュメント群（docs/README.md 参照）
│   ├── README.md
│   ├── spec/
│   ├── architecture/
│   ├── design/
│   └── contributing/
├── crates/                            # Rust 実装（コンパイラ・ツールチェーン）
│   ├── yuzu_base/                     # 共通プリミティブ（FileId, Symbol, Span, FxIndexMap, MAX_SAFE_INT, ICE）
│   ├── yuzu_diagnostics/              # 診断データモデル・エラーコード定義（表示層非依存）
│   ├── yuzu_syntax/                   # Lexer・Parser・Lossless CST (rowan)・Typed AST
│   ├── yuzu_hir/                      # HIR データ構造・AST→HIR ローワリング・SourceMap
│   ├── yuzu_resolve/                  # モジュール DAG 構築・循環検出・名前解決・可視性検査
│   ├── yuzu_ty/                       # 型/行表現・Rémy 行単一化・不透明型・特殊化・リフレクション・TIR 構築
│   ├── yuzu_comptime/                 # TIR 直接評価による CTFE・燃料管理
│   ├── yuzu_analysis/                 # Maranget 網羅性・居住性・定数循環・決定木構築
│   ├── yuzu_js/                       # JS IR・マルチファイル ESM リンク・パターン決定木変換・衛生化・ランタイム埋め込み
│   ├── yuzu_std/                      # 組み込み標準ライブラリメタデータ・ランタイム依存定義
│   ├── yuzu_driver/                   # コンパイル統括・yuzu.json 解析・モジュールグラフ探索・出力書き出し
│   ├── yuzu_cli/                      # `yuzu` バイナリ（clap・ariadne ゼロコピー診断描画・サブコマンド）
│   └── yuzu_test_harness/             # UI テスト共通ハーネス（非公開 dev クレート）
├── std/                               # 最小限の JS ランタイム補助（yuzu_js::runtime_assets から埋め込み）
│   └── runtime/                       # `_std/*.mjs` 出力元
│       ├── runtime.mjs                # $yuzuIntDiv, $yuzuBox, $yuzuTask, $yuzuFromPromise, $yuzuToPromise, $yuzuPromise, $yuzuUnbox, $yuzuSpawn, $yuzuThrow, $yuzuDefine, $yuzuEq
│       ├── core.mjs                   # Int::div, Int::rem, Array::get, String::contains, Dict 等
│       ├── async.mjs                  # Async::all
│       └── json_bridge.mjs            # JSON.parse / JSON.stringify との極小ブリッジ
├── tests/                             # 統合・仕様準拠テスト（クレート横断）
│   ├── ui/                            # 単一ファイルのコンパイル成功/失敗テスト（.yuzu + インラインディレクティブ）
│   │   ├── syntax/
│   │   ├── resolve/
│   │   ├── types/
│   │   ├── rows/
│   │   ├── opaque/
│   │   ├── effects/
│   │   ├── async/
│   │   ├── comptime/
│   │   └── check_fail/
│   └── projects/                      # 複数ファイル・yuzu.json プロジェクト統合テスト
│       ├── order_api/                 # 仕様書 §10 の完全なサンプルプログラム
│       ├── opaque_boundary/           # モジュール境界・pub use 再公開検証
│       └── cycle_error/               # ファイル間循環参照エラー検証
└── xtask/                             # 開発補助タスク（クレート DAG・封じ込め・リンク・エラーコード・コメント衛生検証）
```

> **注記**: 将来フォーマッタや LSP を追加する際は、`crates/yuzu_fmt/`（`yuzu_syntax` のみに依存）や `crates/yuzu_lsp/`（`yuzu_driver` + `tower-lsp` に依存）を並列に足すだけでよく、既存コンパイラクレートへの逆依存は一切発生しません。

---

## 2. クレート依存グラフと境界ルール

コンパイラの保守性を長期にわたって維持する最大の鍵は、**クレート間の依存方向を一方向（DAG）に固定すること**です。

```mermaid
flowchart BT
    base["yuzu_base"]
    diag["yuzu_diagnostics"]
    syntax["yuzu_syntax"]
    hir["yuzu_hir"]
    std["yuzu_std"]
    resolve["yuzu_resolve"]
    ty["yuzu_ty"]
    comptime["yuzu_comptime"]
    analysis["yuzu_analysis"]
    js["yuzu_js"]
    driver["yuzu_driver"]
    cli["yuzu_cli"]

    diag --> base
    syntax --> base
    syntax --> diag
    hir --> base
    hir --> diag
    hir --> syntax
    std --> base
    resolve --> base
    resolve --> diag
    resolve --> hir
    resolve --> std
    ty --> base
    ty --> diag
    ty --> hir
    ty --> resolve
    comptime --> base
    comptime --> diag
    comptime --> hir
    comptime --> resolve
    comptime --> ty
    analysis --> base
    analysis --> diag
    analysis --> hir
    analysis --> ty
    js --> base
    js --> diag
    js --> hir
    js --> ty
    js --> analysis
    js --> std
    driver --> base
    driver --> diag
    driver --> syntax
    driver --> hir
    driver --> std
    driver --> resolve
    driver --> ty
    driver --> comptime
    driver --> analysis
    driver --> js
    cli --> base
    cli --> driver
    cli --> diag
```

### 重要な境界ルール（Architecture Fitness Rules）

1. **`yuzu_ty` と `yuzu_comptime` の相互連携（循環依存の回避）**:
   - パイプライン上は型検査と Comptime 評価が協調動作するが、クレート間の循環依存は Rust が許可しないし保守性も壊す。
   - 解決策として、**依存性逆転の原則（DIP）**を適用する：
     - `yuzu_ty` が `trait ComptimeEngine`（`eval_comptime_fn`, `eval_tir`, `eval_tir_speculative`, `consume_fuel_step`, `max_specializations`）を定義する。
     - `yuzu_comptime` が `yuzu_ty` に依存して `ComptimeEngine` を実装する。
     - `yuzu_driver` が両者を結線（DI）して実行する。
   - これにより、`yuzu_ty` 単体でもモック/スタブ実装で純粋に単体テストでき、`yuzu_comptime` の変更が `yuzu_ty` の再コンパイルを引き起こさない。
2. **CST（`rowan`）の完全封じ込め**:
   - `rowan` に直接依存してよいのは `yuzu_syntax` のみ。`yuzu_hir` は `yuzu_syntax` が公開する Typed AST ラッパだけを参照し、`yuzu_resolve` 以降の下流クレートは `yuzu_syntax` に一切依存しない。
3. **診断レンダラの完全封じ込め**:
   - `ariadne` や端末色出力に依存してよいのは `yuzu_cli` のみ。コアライブラリは純粋な `yuzu_diagnostics::Diagnostic` を返す。
4. **ファイルシステム I/O の封じ込め**:
   - ディスクからのファイル読み書き（`std::fs`）は原則 `yuzu_driver` と `yuzu_cli` に限定する。コアフェーズはインメモリ入力（`&str` / `SourceFile`）で動作し、下位テストを I/O なしで高速・決定的に実行できるようにする。

---

## 3. 各クレートの責務と内部モジュール構成

### `yuzu_base`
- `file.rs`: `FileId`, `SourceFile`, `LineIndex`（UTF-8 バイトオフセット ↔ 行・列変換）
- `symbol.rs`: `Symbol`, `Interner`
- `span.rs`: `Span { file: FileId, range: TextRange }`
- `collections.rs`: `FxBuildHasher`, `FxIndexMap`, `FxIndexSet`, `fx_index_map`, `fx_index_set`（決定性・高速性の統一エイリアス）
- `ice.rs`: 内部コンパイラエラー（ICE）報告用マクロ `ice!`
- `lib.rs`: `MAX_SAFE_INT` 等の共通定数と再エクスポート

### `yuzu_diagnostics`
- `code.rs`: フェーズ別 `ErrorCode`（重大度・タイトル・フェーズを単一マクロで定義）
- `diagnostic.rs`: `Diagnostic`, `Label`, `LabelStyle`, `Severity`, `Suggestion`, `DiagnosticSink`
- `render_plain.rs`: UTF-8・複数行対応のプレーンテキスト診断レンダラ

### `yuzu_syntax`
- `syntax_kind.rs`: マクロ生成の `SyntaxKind`（トークン・構文ノード種別）と `YuzuLanguage`
- `lexer.rs`: 手書き UTF-8 字句解析器（ネストコメント・`///`・`#Tag`・数値リテラル）
- `parser/`: イベント駆動パーサ（`mod.rs`, `event.rs`, `sink.rs`, `lookahead.rs`, `item.rs`, `ty.rs`, `expr.rs`, `stmt.rs`, `pat.rs`）
- `ast/`: `SyntaxNode` をラップする型安全 AST ビュー（`mod.rs`, `items.rs`, `types.rs`, `exprs.rs`, `stmts.rs`, `pats.rs`, `support.rs`）

### `yuzu_hir`
- `id.rs`: `ItemId`, `ExprId`, `StmtId`, `PatId`, `TypeExprId`, `RowUseId`
- `hir.rs`: HIR ノード定義（`ModuleHir`, `FnSig`, `ImportSource`, `SpannedSym`, 宣言・式・文・パターン・型式・エフェクト式）
- `lower/`: AST → HIR ローワリング（`mod.rs`, `item.rs`, `ty.rs`, `expr.rs`, `stmt.rs`, `pat.rs`, `literal.rs`）
- `source_map.rs`: `HirSourceMap`（`ItemId` / `ExprId` / `PatId` / `TypeExprId` → `TextRange` + 脱糖由来 `ExprOrigin`）

### `yuzu_std`
- `lib.rs`: 標準モジュール（`StdModule`）、組み込み型（`StdBuiltinType`）、組み込み関数メタデータ（`StdBuiltinFn` / `StdBuiltinMeta` / `BuiltinArity`）、ランタイムファイル依存関係（`StdRuntimeFile::deps()`）

### `yuzu_resolve`
- `def.rs`: `DefId`, `LocalId`, `TypeParamId`, `DefName`, `Res`, `ResolvedFile`, `ResolvedProject`
- `graph.rs`: `from "..."` パス分類・`extern` 指定子検証・DAG トポロジカルソート・循環パス検出（`E0201`）
- `scope.rs`: ユーザー定義と `std:*` インポートを統合管理する `ScopeTable`
- `collect.rs`: 宣言収集と不動点 `use` / `pub use` 解決
- `resolve.rs`: 式・文・パターン・型式・行変数（`row_uses`）・ローカル変数解決
- `visibility.rs`: 公開到達性と Private-in-Public（`E0208`）検証

### `yuzu_ty`
- `ty/`: 型・行表現と変換（`mod.rs`, `fold.rs`, `canon.rs`, `expand.rs`, `display.rs`）
- `tir/`: 検証・特殊化済み TIR（`mod.rs`, `visit.rs`, `builder.rs`）
- `unify/`: Union-Find・Rémy 行単一化・Lacks 制約・エフェクト行・共帰納ガード（`mod.rs`, `vars.rs`, `row.rs`, `effect.rs`, `coinductive.rs`）
- `infer/`: 双方向型推論・宣言/式/文/パターン/エフェクト/述語/組み込み/Comptime/特殊化（`mod.rs`, `decls.rs`, `lower_ty.rs`, `expr.rs`, `pat.rs`, `effects.rs`, `pred.rs`, `builtins.rs`, `comptime.rs`, `specialize.rs`）
- `abi.rs`: `FnRuntimeAbi`・`EffectAdapt`・`Task` エラー行射影
- `json_spec/`: `std:json` 型駆動デコーダ/エンコーダ特殊化（`mod.rs`, `decode.rs`, `encode.rs`）
- `comptime_api.rs`: `trait ComptimeEngine`, `ComptimeHost`, `ComptimeValue`, `FuelBudget`
- `reflect.rs`: `std:type` リフレクション述語・フィールド/バリアント抽出・`resolve_type_decl`

### `yuzu_comptime`
- `budget.rs`: `EvalBudget`, 値ノード上限, `ComptimeError`, RAII ガード（`CallFrameGuard`, `ConstEvalGuard`, `SpeculativeGuard`）
- `eval.rs`: ゼロコピー TIR インタプリタと `LocalBindingsGuard`
- `ops.rs`: `ResolvedUnaryOp` / `ResolvedBinOp` 評価（安全整数範囲・Gleam 風除算・`BigInt` 上限・UTF-16 比較）
- `builtins.rs`: `Compile::error`・`Int`・`String`・`Array`・`Type` 組み込み関数評価
- `reflect.rs`: `yuzu_ty::reflect` 委譲とメタデータフィールドアクセス
- `lib.rs`: `DefaultComptimeEngine` と `ComptimeEngine` 実装

### `yuzu_analysis`
- `exhaustiveness.rs`: `TirVisitor` ベースの Maranget パターン行列検査（`E0410` / `W0410`）
- `inhabited.rs`: 再帰型・空バリアントを考慮した最小不動点居住性判定（`is_inhabited`）
- `decision_tree.rs`: パターンマッチ決定木（`DecisionTree` / `AccessPath`）構築
- `const_order.rs`: モジュール内 eager `const` 循環検出（`E0501`）とトポロジカル評価順算出

### `yuzu_js`
- `ast.rs`: ES Module 向け JS AST（`JsModule`, `JsImport`, `JsStmt`, `JsExpr`, `JsPat`）
- `hygiene.rs`: JS 予約語・制限識別子・非書き込みグローバルの衛生化とシャドーイング解決
- `naming.rs`: `$yuzu_async_<id>` / `$yuzu_priv_<id>` / デュアルエクスポート判定 / `ModuleNames`
- `imports.rs`: `StdRuntimeFile::deps()` 推移依存閉包と ESM インポート管理（`ImportTable`）
- `extern_abi.rs`: `TirExternFn` からのコールバック適合・`#JsError`・`Task` 計画
- `link.rs`: マルチファイル ESM リンク計画（`plan_project_links`）
- `runtime_assets.rs`: `std/runtime/*.mjs` の埋め込みアセット
- `lower/`: Destination-Driven TIR → JS AST ローワリング（`mod.rs`, `item.rs`, `async_abi.rs`, `extern_abi.rs`, `expr.rs`, `stmt.rs`, `pattern.rs`）
- `printer.rs`: 防御的括弧付け・`\u{2028}`/`\u{2029}` エスケープ対応の ESM プリティプリンタ

### `yuzu_driver`
- `lib.rs`: 単一ファイル・プロジェクト全体のコンパイル統括 API
- `manifest.rs`: `yuzu.json` 探索・検証（`E0002`）
- `graph.rs`: `ModuleGraph` による推移的インポート探索と統一パス正規化
- `emit_fs.rs`: 出力パス境界検証（`outDir` 脱出・`_std/` 予約パス衝突・コンパイル済み `.mjs` 衝突の `E0003` 検出）と `.mjs` / `extern` / `_std/*.mjs` 書き出し

### `yuzu_cli`
- `main.rs`: `clap` サブコマンド（`check`, `build`, `run`, `explain`）と Node.js 実行・終了コード伝播
- `render.rs`: ゼロコピー `MultiFileCache<'src>` による `ariadne` 診断描画と JSON 出力

---

## 4. 命名・コーディング規約

- **クレート名**: すべて `yuzu_` プレフィックスの `snake_case`。
- **ID 型**: すべて newtype または `la_arena::Idx<T>` でラップし、生の `usize` / `u32` を受け渡さない（ID の取り違えをコンパイル時に防止）。
- **診断テストの必須化**: 新しいエラーコードを追加する際は、必ず対応する `tests/ui/` テストとスナップショットを同一 PR で追加する。
- **不変条件の文書化**: 各クレートの `lib.rs` 先頭ドキュメントコメントに「このクレートの入力前提（Preconditions）」と「出力保証（Postconditions）」を明記する。
