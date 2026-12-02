# テスト戦略と CI 品質ゲート

本ドキュメントは、Yuzu の**実用的な型健全性**と**リファクタリング耐性**を継続的に保証するための多層テスト構成と CI 検証パイプラインを定義します。

---

## 1. テスト設計の基本方針

1. **仕様とのトレーサビリティ**: [`language-spec.md`](../spec/language-spec.md) のすべての規則・エッジケースに対し、対応する自動テストを維持する。
2. **負のテスト（Compile-Fail）を同等に重視**: 不正なプログラム（不透明型漏れ、Lacks 違反、未捕捉 `Throw`、非網羅 `match`、循環参照、comptime 燃料超過等）が適切なエラーコードで拒否されることを網羅検証する。
3. **リファクタリング耐性**: 内部実装の細部ではなく、各クレートの公開契約（CST、診断、TIR 性質、出力 `.mjs`、Node.js 実行結果、CLI 動作）を検証する。
4. **高速・決定的**: 下位レイヤー（Unit / UI / Property）はインメモリ実行とし、手元で数秒以内に完結するフィードバックループを保つ。

---

## 2. テスト構成

```mermaid
flowchart TD
    L4["Layer 4: Node.js E2E & CLI 統合テスト<br/>yuzu_driver/tests/e2e/ & yuzu_cli/tests/cli.rs & tests/projects/"]
    L3["Layer 3: UI 仕様準拠テスト (yuzu_test_harness)<br/>tests/ui/**/*.yuzu — エラーコード E0xxx/W0xxx と正常系検証"]
    L2["Layer 2: Property-Based テスト (proptest)<br/>Lossless CST ラウンドトリップ・クラッシュ耐性"]
    L1["Layer 1: クレート内単体テスト (cargo test)<br/>Lexer/Parser/HIR/Resolve/Unify/Comptime/Analysis/JS/Driver"]

    L4 --> L3 --> L2 --> L1
```

### Layer 1: クレート内単体テスト
各クレートの内部アルゴリズムと境界条件を検証する。
- `yuzu_syntax`: ネストブロックコメント、`///` vs `////`、先読み（`f<T>(x)` vs 比較式、クロージャ）、エラー回復
- `yuzu_hir`: 文字列エスケープ、安全整数境界、構文エラー回復
- `yuzu_resolve`: 循環インポート検出、`use` 不動点解決、インライン `mod` スコープ、Private-in-Public
- `yuzu_ty`: 行多相単一化・Lacks 制約・Occurs Check・共帰納展開・再帰型エイリアス・不透明型境界
- `yuzu_comptime`: 燃料制限・再帰深度制限・`BigInt`・CTFE 評価
- `yuzu_analysis`: Maranget 網羅性検査・Row Narrowing・決定木構築・定数循環検査
- `yuzu_js`: JS 予約語衛生化・プリンタ優先順位・ランタイム依存閉包・ESM コード生成

### Layer 2: Property-Based テスト（`proptest`）
- **Lossless Round-Trip**: 任意の UTF-8 文字列 `s` に対し、`parse(s).syntax().text() == s` が成立しパニックしない。
- **Crash-Freedom**: ランダム入力に対し ICE せず `Diagnostic` を返して終了する。

### Layer 3: UI テスト（`tests/ui/` & `crates/yuzu_driver/tests/ui.rs`）
`yuzu_test_harness` が `tests/ui/**/*.yuzu` を検出し、インラインディレクティブ（`// mode: check-pass | check-fail`, `//~ ERROR E0xxx` 等）で正常系・異常系を検証する。

### Layer 4: Node.js E2E ＆ CLI 統合テスト
生成された `.mjs` を **Node.js LTS（`node --unhandled-rejections=throw`）** で実実行し、実行時意味論を検証する。
- `crates/yuzu_driver/tests/e2e/`: 領域別モジュール（`core`, `types_and_rows`, `effects_and_async`, `extern_ffi`, `comptime_and_json`, `multifile_and_projects`, `codegen_and_runtime`）でプリミティブ・行多相・バリアント・不透明型・`Ask`/`Throw`/`provide`/`try-catch`・`async`/`Task`/Thenable ボックス化・`extern` FFI・CTFE/`std:json`・複数ファイルプロジェクト（`tests/projects/{order_api,opaque_boundary,cycle_error}`）を検証。
- `crates/yuzu_cli/tests/cli.rs`: `yuzu check` / `build` / `run` / `explain`、マルチバイト UTF-8 診断表示、`--message-format json`、`--comptime-limit`、Node.js 終了コード伝播、`yuzu.json` の `outDir` 解決、相対 `extern` アセットコピー。

---

## 3. 仕様トレーサビリティマトリクス

| 仕様セクション | 主な検証対象 | 主なテスト配置 |
| :--- | :--- | :--- |
| §2 字句・基本構文 | コメントネスト、`///`、予約語、`let`/`let mut`/`const` | `tests/ui/syntax/` |
| §3.1 プリミティブ・コンテナ | `Int` 安全整数範囲、`BigInt`、`Float`、タプル、配列、`Dict` | `tests/ui/types/`, E2E |
| §3.2 レコード行多相 | 閉/開レコード、スプレッド上書き・拡張、Lacks 制約 | `tests/ui/rows/`, `yuzu_ty` Unit |
| §3.3 多相バリアント | `#Tag` 推論、`Option`/`Result`、`match` Row Narrowing | `tests/ui/rows/`, E2E |
| §3.4 不透明型 | モジュール内透過性、モジュール外不透明性、ゼロコスト消去 | `tests/ui/opaque/`, `tests/projects/opaque_boundary/` |
| §4 式・演算子・制御構文 | 優先順位、`Int` 除算 `/`・`Int::div`/`Int::rem`、`|>`、`++`、`==`、網羅性検査 | `tests/ui/types/`, `tests/ui/rows/`, E2E |
| §5.1 透過エフェクト | `Ask` 合流、`provide` 消去、`Throw` 部分捕捉、`..E` 伝播、`main` 境界 | `tests/ui/effects/`, E2E |
| §5.2 非同期・`Task` | `async`/`await`、並行 `Task`、Thenable ボックス化、`Async::all` | `tests/ui/async/`, E2E |
| §6 モジュール・名前解決 | インライン `mod`、`pub`/`pub use`、`from` 指定子、`srcDir`、循環禁止 | `tests/ui/resolve/`, `tests/projects/cycle_error/` |
| §7 `comptime` | `comptime fn`、`Compile::error`、燃料上限、`std:type` 特殊化、再帰型 | `tests/ui/comptime/`, E2E |
| §8 FFI・`std:json` | `extern` 例外ラップ、コールバック適応、`Json::decode`/`encode` | `tests/ui/comptime/`, E2E |
| §9 JS 生成・§10 サンプル | ESM 出力形式、予約語衛生化、`order_api` 完全動作 | `tests/projects/order_api/`, E2E, `yuzu_cli` |

---

## 4. CI 品質ゲート（`.github/workflows/`）

1. **`ci.yml` (`check` ジョブ)**:
   - `cargo fmt --all -- --check`
   - `cargo clippy --workspace --all-targets -- -D warnings`
   - `cargo xtask arch-check`
   - `cargo test --workspace`（Unit / Property / UI / CLI / Node.js E2E 全実行）
2. **`ci.yml` (`deny` ジョブ)**:
   - `cargo deny check`
3. **`tier-gate.yml` (`pr-lint-and-tier` ジョブ)**:
   - Conventional Commits 形式の PR タイトル検証
   - Tier 3 保護パスおよび破壊的変更 `!` の自動検知
