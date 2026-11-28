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
│   ├── CODEOWNERS                     # Tier 3 保護パス（spec / adr / CI / lint）の人間承認強制
│   ├── ISSUE_TEMPLATE/                # AI 実行可能 Issue テンプレート（task / decision / bug）
│   ├── pull_request_template.md       # 機械可読 PR テンプレート（Autonomy-Tier / Guardrail 確認）
│   └── workflows/
│       ├── ci.yml                     # fmt / clippy / arch-check / nextest / proptest / e2e / deny
│       ├── tier-gate.yml              # pr-title-lint / Tier 1-3 自動判定 / Anti-Reward-Hacking 検知
│       ├── ai-review.yml              # Tier 2+ 向け独立コンテキスト Reviewer AI 自動監査
│       └── issue-sync.yml             # 依存 Issue 自動アンブロック・Stale in-progress 自動回収
├── docs/                              # 公式ドキュメント群（docs/README.md 参照）
│   ├── README.md
│   ├── spec/
│   ├── architecture/
│   ├── design/
│   ├── testing/
│   ├── contributing/
│   └── adr/
├── crates/                            # Rust 実装（コンパイラ・ツールチェーン）
│   ├── yuzu_base/                     # 共通プリミティブ（FileId, Symbol, Span, FxIndexMap, ICE）
│   ├── yuzu_diagnostics/              # 診断データモデル・エラーコード定義（表示層非依存）
│   ├── yuzu_syntax/                   # Lexer・Parser・Lossless CST (rowan)・Typed AST
│   ├── yuzu_hir/                      # HIR データ構造・AST→HIR ローワリング・SourceMap
│   ├── yuzu_resolve/                  # モジュール DAG 構築・循環検出・名前解決・可視性検査
│   ├── yuzu_ty/                       # 型/行表現・Rémy 行単一化・不透明型・TIR 構築
│   ├── yuzu_comptime/                 # CTFE 評価器・燃料管理・comptime T: type 特殊化
│   ├── yuzu_analysis/                 # Maranget 網羅性・Row Narrowing・Task Must-Use・detach 検査
│   ├── yuzu_js/                       # JS IR・パターン決定木変換・衛生化・ESM/SourceMap 出力
│   ├── yuzu_std/                      # 組み込み標準ライブラリ（std/* の埋め込みとメタデータ）
│   ├── yuzu_driver/                   # コンパイル統括・yuzu.json 解析・増分キャッシュ・並列実行
│   ├── yuzu_cli/                      # `yuzu` バイナリ（clap・ariadne 診断描画・サブコマンド）
│   └── yuzu_test_harness/             # UI / E2E テスト共通ハーネス（非公開 dev クレート）
├── std/                               # Yuzu 標準ライブラリソース（yuzu_std に組み込み）
│   ├── prelude.yuzu                   # Option, Result, プリミティブ補助モジュール宣言
│   ├── core.yuzu                      # Int, Float, BigInt, String, Array, Dict
│   ├── async.yuzu                     # Async::all, Async::race 等
│   ├── ffi.yuzu                       # Unknown 型と安全な変換補助
│   ├── json.yuzu                      # Json::Value, Json::decode, Json::encode（comptime 実装）
│   ├── type.yuzu                      # std:type コンパイラ組み込みリフレクション宣言
│   └── runtime/                       # 最小限の JS ランタイム補助（_std/*.mjs 出力元）
│       ├── runtime.mjs                # $yuzuEq, $yuzuSpawn, $yuzuThrow 補助
│       ├── core.mjs                   # Int::div, Int::rem, Array::get, String::contains 等
│       ├── async.mjs                  # Promise.all ラッパ等
│       └── json_bridge.mjs            # JSON.parse / JSON.stringify との極小ブリッジ
├── tests/                             # 統合・仕様準拠テスト（クレート横断）
│   ├── ui/                            # 単一ファイルのコンパイル成功/失敗テスト（.yuzu + snapshot）
│   │   ├── syntax/
│   │   ├── resolve/
│   │   ├── types/
│   │   ├── rows/
│   │   ├── opaque/
│   │   ├── effects/
│   │   ├── async_must_use/
│   │   ├── comptime/
│   │   └── ffi/
│   ├── projects/                      # 複数ファイル・yuzu.json プロジェクト統合テスト
│   │   ├── order_api/                 # 仕様書 §10 の完全なサンプルプログラム
│   │   ├── opaque_boundary/           # モジュール境界・pub use 再公開検証
│   │   └── cycle_error/               # ファイル間循環参照エラー検証
│   └── e2e/                           # .yuzu → .mjs → Node.js 実行結果検証テスト
│       ├── runner.mjs                 # Node.js テストランナー（--unhandled-rejections=throw）
│       └── cases/
└── xtask/                             # 開発補助タスク（コード生成・エラーコード索引検証等）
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
    cli --> driver
    cli --> diag
```

### 重要な境界ルール（Architecture Fitness Rules）

1. **`yuzu_ty` と `yuzu_comptime` の相互連携（循環依存の回避）**:
   - パイプライン上は型検査と Comptime 特殊化が協調動作するが、クレート間の循環依存は Rust が許可しないし保守性も壊す。
   - 解決策として、**依存性逆転の原則（DIP）**を適用する：
     - `yuzu_ty` が `trait ComptimeEngine`（`eval_const`, `specialize_call` のインターフェース）を定義する。
     - `yuzu_comptime` が `yuzu_ty` に依存して `ComptimeEngine` を実装する。
     - `yuzu_driver` が両者を結線（DI）して実行する。
   - これにより、`yuzu_ty` 単体でもモック/スタブ実装で純粋に単体テストでき、`yuzu_comptime` の変更が `yuzu_ty` の再コンパイルを引き起こさない。
2. **CST（`rowan`）の完全封じ込め**:
   - `rowan` に直接依存してよいのは `yuzu_syntax` のみ。`yuzu_hir` は `yuzu_syntax` が公開する Typed AST ラッパだけを参照し、`yuzu_resolve` 以降の下流クレートは `yuzu_syntax` に一切依存しない。
3. **診断レンダラの完全封じ込め**:
   - `ariadne` や端末色出力に依存してよいのは `yuzu_cli` のみ。コアライブラリは純粋な `yuzu_diagnostics::Diagnostic` を返す。
4. **ファイルシステム I/O の封じ込め**:
   - ディスクからのファイル読み書き（`std::fs`）は原則 `yuzu_driver` と `yuzu_cli` に限定する。コアフェーズは `SourceDb` トレイト（インメモリ実装可能）経由でテキストを受け取り、全テストを I/O なしで高速・決定的に実行できるようにする。

---

## 3. 各クレートの責務と内部モジュール構成指針

各クレートが肥大化しないよう、代表的な内部モジュール分割指針を定めます。

### `yuzu_base`
- `file.rs`: `FileId`, `SourceFile`, `LineIndex`（バイトオフセット ↔ 行・列変換）
- `symbol.rs`: `Symbol`, `Interner`, `InternerSnapshot`
- `span.rs`: `Span { file: FileId, range: TextRange }`
- `collections.rs`: `FxIndexMap`, `FxIndexSet`, `FxHashMap`（決定性・高速性の統一エイリアス）
- `ice.rs`: 内部コンパイラエラー（ICE）報告用マクロ

### `yuzu_syntax`
- `syntax_kind.rs`: 全トークン・構文ノード種別 `SyntaxKind`
- `lexer.rs`: 手書き UTF-8 字句解析器（ネストコメント・`///`・`#Tag`・数値リテラル）
- `parser/`: イベント駆動パーサ（`event.rs`, `sink.rs`, `item.rs`, `ty.rs`, `expr.rs`, `pat.rs`, `stmt.rs`）
- `ast/`: `SyntaxNode` をラップする型安全 AST ビュー（`nodes.rs`, `tokens.rs`, `support.rs`）

### `yuzu_hir`
- `id.rs`: `ModuleId`, `DefId`, `ExprId`, `PatId`, `TypeExprId`, `LocalId`
- `hir.rs`: HIR ノード定義（モジュール、宣言、式、文、パターン、型式、エフェクト式）
- `lower.rs`: AST → HIR ローワリング（`|>` 脱糖、省略記法展開、ソースマップ記録）
- `source_map.rs`: `HirSourceMap`（`ExprId` / `PatId` / `TypeExprId` → `Span` + 脱糖由来 `Origin`）

### `yuzu_resolve`
- `graph.rs`: `from "..."` パス解決（`./`, `../`, `#/`, `std:`, `npm:`）、DAG 構築、循環パス検出
- `scope.rs`: レキシカルインライン `mod` スコープ、シャドーイング、Prelude、名前衝突検出
- `visibility.rs`: `pub` / `pub use` / 非公開要素の可視性検証
- `interface.rs`: `ModuleInterface` の構築とハッシュ計算

### `yuzu_ty`
- `ty.rs`: `Ty`, `RecordRow`, `VariantRow`, `EffectRow`, `OpaqueTypeId`, `TypeAliasId`
- `unify.rs`: Union-Find、一般化レベル、Rémy 行単一化、Lacks 制約、遅延再帰展開・収縮性検査
- `infer/`: 双方向型推論・式/文/パターン/エフェクト検査・演算子制約解決
- `comptime_hook.rs`: `trait ComptimeEngine`（`yuzu_comptime` との疎結合インターフェース）
- `tir.rs`: `TirModule`, `TirFn`, `TirExpr`, `ResolvedOp`, `EffectAbi`

### `yuzu_comptime`
- `value.rs`: `ComptimeValue`（定数評価値・`TypeRef`）
- `fuel.rs`: ステップ数上限・再帰深度・特殊化深度ガード
- `eval.rs`: `comptime fn` / `const` 決定論的インタプリタ、`Compile::error` 発火
- `reflect.rs`: `std:type` 組み込み関数（`isRecord`, `fields`, `variants`, `isOpaque`, `hasDecl`, `callDecl`）
- `specialize.rs`: `comptime T: type` の部分評価・キャッシュ・再帰型 Tie-the-knot 特殊化

### `yuzu_analysis`
- `exhaustiveness.rs`: Maranget パターン行列アルゴリズム（網羅性・冗長性・Row Narrowing 検証）
- `decision_tree.rs`: パターンマッチ決定木（`yuzu_js` へ受け渡し）
- `cfg.rs`: TIR からの読み取り専用軽量 CFG 構築
- `must_use.rs`: `Task<T, E>`（および `Task` を含む複合型）の Must-Use データフロー解析
- `async_rules.rs`: `detach` 内の `Throw` 完全消去検査、`await` コンテキスト検査

### `yuzu_js`
- `ast.rs`: ES Module 向け JS AST（`JsModule`, `JsStmt`, `JsExpr`, `JsPat`）
- `hygiene.rs`: JS 予約語衝突回避・ローカル変数シャドーイング衛生化
- `lower/`: TIR → JS AST ローワリング（式→文展開、エフェクト `ctx` 伝播、`$yuzuThrow`、`extern` ラッパ、決定木→`if`/`switch`）
- `printer.rs`: 人間可読な JS プリティプリンタ
- `sourcemap.rs`: Source Map v3（VLQ エンコード・`.mjs.map` 生成）

---

## 4. 命名・コーディング規約

- **クレート名**: すべて `yuzu_` プレフィックスの `snake_case`。
- **ID 型**: すべて newtype または `la_arena::Idx<T>` でラップし、生の `usize` / `u32` を受け渡さない（ID の取り違えをコンパイル時に防止）。
- **診断テストの必須化**: 新しいエラーコードを追加する際は、必ず対応する `tests/ui/` テストとスナップショットを同一 PR で追加する。
- **不変条件の文書化**: 各クレートの `lib.rs` 先頭ドキュメントコメントに「このクレートの入力前提（Preconditions）」と「出力保証（Postconditions）」を明記する。
