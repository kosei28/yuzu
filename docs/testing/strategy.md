# テスト戦略（Testing & Verification Strategy）

本ドキュメントは、Yuzu の最重要目標である**「完全な型健全性（Soundness）」**と**「長期的な保守性・リファクタリング耐性」**を継続的に保証するための多層テスト戦略と CI 設計を定義します。

---

## 1. テスト設計の基本方針

1. **「仕様の各項目 = テスト群」のトレーサビリティ**: [`language-spec.md`](../spec/language-spec.md) のすべての規則・エッジケースに対し、対応する自動テストが存在する状態を維持する。
2. **健全性（Soundness）の負のテストを同等に重視**: 「正しいプログラムが通る」だけでなく、「不正なプログラム（不透明型漏れ、Lacks 違反、未捕捉 `Throw`、未消費 `Task`、`detach` 内エラー、循環参照）が**確実に適切なエラーコードで拒否される**」ことを網羅検証する。
3. **リファクタリング耐性**: 内部データ構造の細部に過剰結合したテストを避け、各クレートの公開契約（CST、診断、TIR 性質、出力 `.mjs`、Node.js 実行結果）に対してテストを書く。
4. **高速・決定的・I/O 最小**: 下位レイヤー（Unit / Snapshot / Property）はインメモリ実行とし、手元で数秒以内に回せるフィードバックループを保つ。

---

## 2. 多層テストピラミッド

```mermaid
flowchart TD
    L5["Layer 5: End-to-End 実行テスト (Node.js ESM)<br/>tests/e2e/ & tests/projects/ — 実行時意味論・Unhandled Rejection 0 検証"]
    L4["Layer 4: Property-Based / Fuzz テスト (proptest)<br/>Lossless ラウンドトリップ・クラッシュ耐性・行単一化の代数的不変条件"]
    L3["Layer 3: UI / Compile-Fail & Pass テスト (yuzu_test_harness)<br/>tests/ui/**/*.yuzu — 全エラーコード E0xxx と出力 .mjs の回帰固定"]
    L2["Layer 2: フェーズ別 Snapshot テスト (insta)<br/>Lexer / CST / HIR / Type Trace / Diagnostic 表示 / JS 出力"]
    L1["Layer 1: クレート内単体テスト (cargo test)<br/>Interner / UnifyTable / Lacks / 収縮性検査 / Maranget 行列 / JS 衛生化"]

    L5 --> L4 --> L3 --> L2 --> L1
```

---

## 3. 各レイヤーの具体設計

### Layer 1: クレート内単体テスト（Unit Tests）
各クレートの内部アルゴリズムの境界条件をピンポイントで検証する。
- **`yuzu_syntax`**: ネストブロックコメント（3 重ネスト・未終端）、`///` vs `////`、安全整数境界 `9007199254740991` / `9007199254740992`、`f<T>(x)` vs `a < b > c` 先読み。
- **`yuzu_resolve`**: 3 ノード以上の循環インポート検出、インライン `mod` レキシカルスコープ・内側シャドーイング・外→内 `pub` 境界、Private-in-Public 検出。
- **`yuzu_ty`**:
  - レコード行単一化（順序不問、Lacks 制約伝播、重複フィールド拒否、Occurs Check）
  - バリアント行単一化（ペイロードなし `#None` vs `#None(())` 不一致）
  - 再帰型エイリアスの収縮性検査（`Json::Value` 許可、`type A = B; type B = A;` 拒否）
  - 不透明型の定義モジュール内外での透過/不透明切替
- **`yuzu_comptime`**: 燃料切れ停止、再帰深度制限、`BigInt` 演算、Tie-the-knot 再帰特殊化。
- **`yuzu_analysis`**: Maranget 行列（OR パターン、ガード非絞り込み、開いたバリアントの Row Narrowing）、`Task` Must-Use の分岐合流・`let mut` 再代入・ネスト構造体。
- **`yuzu_js`**: JS 予約語（`class`, `default`, `switch`, `eval`）の無衝突リネーム、ローカルシャドーイング連番化、VLQ Source Map エンコード。

### Layer 2: フェーズ別 Snapshot テスト（`insta`）
パーサ・HIR・診断表示・JS 出力の回帰（意図しない変化）を `insta` スナップショットでロックする。
- **CST スナップショット**: 正常コードおよび構文エラーを含むコードのエラー回復結果。
- **診断スナップショット**: `ariadne` による色なし（plain ASCII）レンダリング結果を保存し、エラーメッセージの可読性劣化を防ぐ。
- **JS コード生成スナップショット**: `if` 式・`match` 決定木・`try ... catch`・`provide`/`Ask`・`extern`・`Json::decode` 特殊化結果の人間可読性をレビュー・固定する。

### Layer 3: UI / 仕様準拠テスト（`tests/ui/` & `tests/projects/`）
`crates/yuzu_test_harness` が `tests/ui/**/*.yuzu` を自動検出し、ファイル内ディレクティブで期待動作を検証する。

```rust
// tests/ui/async_must_use/unawaited_branch.yuzu
// mode: check-fail
// expect-error: E0430

async fn work() -> Int { 1 }

pub async fn bad(flag: Bool) -> Int {
  let t = work(); //~ ERROR E0430: `Task<Int, Never>` はすべての正常終了経路で消費される必要があります
  if flag {
    await t
  } else {
    0
  }
}
```

- **単一ファイルモード**: `check-pass`, `check-fail`（行番号・エラーコード・スナップショット `.stderr` 一致）, `build-pass`（出力 `.mjs` スナップショット一致）。
- **複数ファイルプロジェクトモード（`tests/projects/`）**:
  - `yuzu.json` を含む実プロジェクト構成でビルドを実行。
  - `order_api/`（仕様 §10 の完全サンプル）、`opaque_boundary/`（ファイル跨ぎ不透明型・`pub use` 再公開）、`cycle_error/`（循環インポートのマルチファイルスパン検証）、`incremental_cutoff/`（関数本体のみ変更時に下流モジュールがキャッシュヒットすることの検証）。

### Layer 4: Property-Based & Fuzz テスト（`proptest`）
手書きテストでは見落としやすいコーナーケースと代数的不変条件を自動生成入力で検証する。

| 対象 | 検証する不変条件（Property） |
| :--- | :--- |
| **Lexer & Parser** | **Lossless Round-Trip**: 任意の UTF-8 文字列 `s` に対し、`parse(s).syntax().text() == s` が常に成立し、絶対にパニックしない。 |
| **全フロントエンド〜型検査** | **Crash-Freedom**: 任意のランダム/ミューテーション済み Yuzu トークン列に対し、パニック（ICE）せず `Diagnostic` を返して有限時間で終了する。 |
| **Row Unification** | ・**反射律**: `unify(r, r)` は常に成功<br>・**対称律**: `unify(r1, r2)` の成否と結果は `unify(r2, r1)` と同値<br>・**フィールド順不問**: レコードフィールド／バリアントタグの記述順をシャッフルしても同一の正規化型へ単一化される<br>・**Lacks 保存**: 単一化後のいかなるレコード行にも重複ラベルが存在しない |
| **Comptime 評価器** | **決定性と終了性**: 任意の生成 `comptime` 式に対し、同一入力で 2 回評価した結果が完全一致し、燃料上限内で必ず終了する。 |
| **JS 出力構文妥当性** | コンパイルに成功した任意の Yuzu プログラムの出力 `.mjs` は、Node.js（`node --check`）の構文検査を 100% 通過する。 |

### Layer 5: End-to-End 実行テスト（Node.js ESM）
生成された `.mjs` を実際に **Node.js LTS（`node --unhandled-rejections=throw --enable-source-maps`）** 上で実行し、実行時意味論を検証する。

重点検証シナリオ：
1. **並行 `Task` と早期失敗の安全性**: `userTask` と `cartTask` を並行起動し、`await userTask` が `#NotFound` を送出した後、遅れて `cartTask` が拒否されても `--unhandled-rejections=throw` 下で Node.js プロセスがクラッシュしないこと！
2. **部分エラー捕捉**: `try ... catch` が指定タグのみ捕捉し、未指定タグを `$yuzuThrow` として外側へ正しく再送出すること。
3. **`provide` のネストと部分上書き**: 内側 `provide` が外側コンテキストを破壊せずシャドーイングし、抜けた後に外側コンテキストが維持されること。
4. **構造的等値 `==` / `!=`**: ネストしたレコード・バリアント・タプル・配列・`Dict` の値一致・不一致。
5. **`std:json` ラウンドトリップ**: 不透明型の `parseJson`/`toJson` 委譲、レコード内 `"type"`/`"value"` キーとの非衝突、`__proto__` キーを含む JSON の安全なデコード（プロトタイプ汚染なし）、仕様 §10 の `handlePostOrder` の正常系（201）・不正 JSON（400）・不正 Email/Payment（422）全経路。
6. **`extern` FFI 例外変換**: 同期例外・非同期 Promise 拒否を起こす JS 関数が `Throw<[#JsError(Unknown)]>` として捕捉可能であること。
7. **Source Map v3 検証**: 実行時エラーまたは意図的スタックトレース取得時に、元の `.yuzu` ファイル名・行番号が復元されること。

---

## 4. 仕様トレーサビリティマトリクス

仕様書 [`language-spec.md`](../spec/language-spec.md) の各章とテスト配置を 1 対 1 で対応付けます。

| 仕様セクション | 主な検証対象 | 対応テストディレクトリ |
| :--- | :--- | :--- |
| §2 字句・基本構文 | コメントネスト、`///`、予約語、式ブロック、`let`/`let mut`/`const` | `tests/ui/syntax/` |
| §3.1 プリミティブ・コンテナ | `Int` 安全整数範囲、`BigInt`、`Float`、タプル、配列 | `tests/ui/types/`, `tests/e2e/cases/primitives/` |
| §3.2 レコード行多相 | 閉/開レコード、スプレッド上書き・拡張、Lacks 制約 | `tests/ui/rows/`, `proptest` |
| §3.3 多相バリアント | `#Tag` 推論、`Option`/`Result`、`match` Row Narrowing | `tests/ui/rows/`, `tests/e2e/cases/variants/` |
| §3.4 不透明型 | モジュール内透過性、モジュール外不透明性、ゼロコスト消去 | `tests/ui/opaque/`, `tests/projects/opaque_boundary/` |
| §4 式・演算子・制御構文 | 優先順位・非結合、`Int::div`/`Int::rem`、`|>` 呼び出し形必須、`++`、`==`、網羅性検査、ガード、クロージャ | `tests/ui/types/`, `tests/e2e/cases/control_flow/` |
| §5.1 透過エフェクト | `Ask` 自動合流、`provide` 部分消去、`Throw` 部分捕捉、`..E` 高階伝播 | `tests/ui/effects/`, `tests/e2e/cases/effects/` |
| §5.2 非同期・`Task`・`detach` | `async`/`await`、並行 `Task`、Must-Use 全禁止パターン、`detach` 純粋エラー | `tests/ui/async_must_use/`, `tests/e2e/cases/async/` |
| §6 モジュール・名前解決 | インライン `mod` レキシカルスコープ、`pub`/`pub use`、`from` 指定子、`srcDir`、循環禁止 | `tests/ui/resolve/`, `tests/projects/cycle_error/` |
| §7 `comptime` | `comptime fn`、`Compile::error`、ステップ上限、`std:type` 特殊化、再帰型 | `tests/ui/comptime/`, `tests/e2e/cases/comptime/` |
| §8 FFI・`std:json` | `extern` 例外ラップ、`Json::decode`/`encode`、不透明型委譲、`Option<Option<T>>`/`Option<Json::Value>` 禁止 | `tests/ui/ffi/`, `tests/e2e/cases/json/` |
| §9 JS 生成・§10 サンプル | ESM 出力形式、予約語衛生化、`order_api` 完全動作 | `tests/projects/order_api/`, `tests/e2e/` |

---

## 5. CI パイプラインと品質ゲート（AI 自律マージの検証基盤）

AI 駆動開発において人間の全 PR 目視レビューを代替するため、GitHub Actions（`.github/workflows/`）で以下を**すべて必須ゲート**として機械強制します（運用全体は [`git-workflow.md`](../contributing/git-workflow.md) / [`ai-guardrails.md`](../contributing/ai-guardrails.md) 参照）：

1. **Format & Lint**: `cargo fmt --all -- --check`、`cargo clippy --workspace --all-targets -- -D warnings`（`unsafe` 禁止・`unwrap_used` 禁止・`HashMap` 直接使用禁止を含む）
2. **依存監査**: `cargo deny check`（ライセンス・重複・脆弱性・禁止クレート）
3. **アーキテクチャ・仕様整合チェック（`cargo xtask arch-check`）**: クレート依存 DAG 違反ゼロ、外部クレート封じ込め、全 `ErrorCode` に対応する `tests/ui/` テスト存在、`docs/` 相対リンク切れゼロ
4. **PR 規約・Tier 自動判定（`tier-gate.yml`）**: Conventional Commits 形式検証、Tier 1〜3 自動分類、Anti-Reward-Hacking 検知（既存テスト削除・`#[ignore]`・`#[allow]` 増加・保護パス変更時は自動で Tier 3 人間ゲートへ昇格）
5. **Unit / Snapshot / UI Tests**: `cargo nextest run --workspace`（`*.snap.new` 残存ゼロ検証含む）
6. **Property Tests**: `PROPTEST_CASES=512 cargo nextest run --test '*prop*'`
7. **Node.js E2E Tests**: `cargo test --test e2e`（Node.js LTS、`--unhandled-rejections=throw` 有効）
8. **独立 AI レビュー（`ai-review.yml`、Tier 2 以上）**: 実装セッションから独立した Reviewer AI による仕様整合・エッジケース・テスト妥当性の自動監査
9. **夜間ジョブ（Nightly）**: 長時間 `proptest`（`PROPTEST_CASES=10000`）、`cargo-llvm-cov` カバレッジ計測、Deno / Bun での ESM 互換性確認（失敗時は AI が自動 Revert＋最小再現修正 PR を起票）
