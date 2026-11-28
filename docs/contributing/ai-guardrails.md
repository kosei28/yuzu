# AI 駆動開発の機械的ガードレール設計

本ドキュメントは、**人間のレビュー介入を最小化しながらコンパイラの健全性と長期保守性を維持する**ための、機械的検証（Fitness Functions）・Anti-Reward-Hacking・エージェント運用ルールを定義します。

> **基本原則**: 「人間に見つけてほしいこと」はすべて **CI・Lint・`xtask`・テストハーネスへ機械化** する。人間レビューの代替をプロンプトのお願いだけに頼らない。

---

## 1. 人間レビューを代替する 5 つの機械的ガードレール

### 1.1 アーキテクチャ適合検査（`cargo xtask arch-check`）
AI が場当たり的にクレート間依存を増やして密結合させるのを防ぐため、`cargo metadata` を解析して以下を CI で自動検証します：

1. **クレート依存 DAG 制約**: [`directory-structure.md`](../architecture/directory-structure.md) で定義した許可依存リスト以外のクレート依存を即エラーにする（例：`yuzu_ty` → `yuzu_syntax` や `yuzu_js` → `yuzu_resolve` を物理的に禁止）。
2. **外部クレート封じ込め検証**:
   - `rowan` への直接依存は `yuzu_syntax` のみ許可。
   - `ariadne` への直接依存は `yuzu_cli` のみ許可。
   - `rayon` への直接依存は `yuzu_driver` のみ許可。
3. **エラーコード網羅検証**: `yuzu_diagnostics` に定義された全 `ErrorCode` について、`tests/ui/` 配下に少なくとも 1 件のテストが存在することを検証する。
4. **ドキュメント整合検証**: `docs/` 内の相対 Markdown リンク切れゼロを自動検証する。

### 1.2 コンパイラ・Clippy による厳格な決定論＆安全性強制
ワークスペースルート `Cargo.toml` の `[workspace.lints]` で以下を `-D warnings` で強制します：

- `#![forbid(unsafe_code)]`（全クレート）
- `clippy::unwrap_used = "deny"` / `clippy::expect_used = "deny"`（テストコード除く。内部不変条件のみ `yuzu_base::ice!` を使用）
- `clippy::disallowed_types`（`clippy.toml`）：ライブラリクレート内での `std::collections::HashMap` / `HashSet` 直接使用を禁止し、`yuzu_base::FxIndexMap` / `FxIndexSet` を強制（非決定性の根絶）
- `clippy::print_stdout = "deny"` / `clippy::print_stderr = "deny"`（`yuzu_cli` 以外。デバッグ出力漏れ防止）

### 1.3 Anti-Reward-Hacking（AI の「テスト誤魔化し」機械検知）
AI エージェントが CI を通すために品質を落とす典型パターンを、CI の `tier-gate` ワークフローで自動検知し **Tier 3（人間承認必須）へ強制昇格** させます：

| 検知するパターン | 検知方法 | 自動アクション |
| :--- | :--- | :--- |
| 既存テストファイルの削除・テスト関数の削除 | `git diff` で `tests/` 配下の削除行・`#[test]` 減少を検出 | Tier 3 強制昇格（`needs-human`） |
| `#[ignore]`・`#[allow(clippy::...)]`・`#[allow(dead_code)]` の新規追加 | diff パターン検査 | Tier 3 強制昇格（または理由コメント＋Tier 2 Reviewer 承認必須） |
| `Cargo.toml` の `[workspace.lints]` や `deny.toml` / `.github/workflows/` の変更 | `CODEOWNERS` / パスフィルタ | Tier 3 強制昇格 |
| `docs/spec/language-spec.md` または `docs/adr/` の変更 | `CODEOWNERS` / パスフィルタ | Tier 3 強制昇格 |
| PR タイトルに `!` または本文に `BREAKING CHANGE:` | `pr-title-lint` / `tier-gate` | Tier 3 強制昇格 |
| `*.snap.new` の未承認コミット | CI ファイル存在チェック | 即時 CI 失敗 |

### 1.4 独立コンテキストによる AI クロスレビュー（Tier 2）
同一セッション内の AI は自分の設計を正当化するバイアスを持つため、Tier 2 以上の PR では**実装履歴を知らないクリーンなコンテキストの Reviewer AI** が以下だけを受け取って監査します：
- PR の `git diff`
- 参照先の仕様セクション（`docs/spec/language-spec.md`）および該当設計書（`docs/design/*.md`）
- テスト実行結果・スナップショット差分

Reviewer AI は構造化 JSON / Markdown で `APPROVE` / `REQUEST_CHANGES ([must] リスト)` / `ESCALATE (needs-human)` のいずれかを出力します。

### 1.5 不変条件ベースのプロパティテスト & Node.js 実機検証
AI が書いた個別ユニットテストだけでは、実装とテストが同じ誤解を共有するリスクがあります。それを防ぐため、実装詳細から独立した**仕様レベルのオラクル**を常時回します：
- **Lossless CST 不変条件**: 任意 UTF-8 入力で `parse(s).text() == s` かつパニックゼロ（`proptest`）
- **行単一化の代数的不変条件**: 反射律・対称律・順序不問・Lacks 一意性（`proptest`）
- **Node.js 実機オラクル**: `node --unhandled-rejections=throw --enable-source-maps` 上での実実行検証

---

## 2. AI エージェント向けコンテキスト最適化設計

AI が少ない試行回数で高品質なコードを一発生成できるよう、リポジトリ自体を **AI-Readable** に保ちます。

1. **単一エントリーポイント [`AGENTS.md`](../../AGENTS.md)**:
   - ルート直下に配置し、AI セッション開始時に最初に読むべき「絶対ルール・コマンド・クレート責務・禁止事項・参照先マップ」を 100 行前後に凝縮する。
2. **1 ファイル 1 責務・適切なファイルサイズ**:
   - ソースファイル・ドキュメントともに目安 400〜600 行以内を保ち、AI が部分読み込みせずに全体文脈を正確に把握できるようにする。
3. **明示的な不変条件コメント**:
   - 各クレートの `lib.rs` 先頭に `Preconditions` / `Postconditions` を明記し、AI がクレート境界の契約を読み違えないようにする。
4. **決定的なエラー出力・トレース**:
   - `YUZU_LOG=yuzu_ty=debug` で単一化や Comptime 展開のステップをテキスト出力可能にし、AI がデバッグ時に仮説検証を自律完結できるようにする。

---

## 3. 人間へのエスカレーション基準（最小介入プロトコル）

AI は以下の条件に該当した場合**のみ**作業を停止して人間に判断を仰ぎます。それ以外は自律解決します。

1. **Tier 3 該当変更**（仕様書変更、ADR 採用/覆し、品質ゲート変更、公開リリース）
2. **自律修正ループの上限到達**（CI 失敗または Reviewer AI 指摘が 3 ラウンド以内に収束しない）
3. **仕様の未定義・矛盾の発見**（[`language-spec.md`](../spec/language-spec.md) に未規定の境界条件で、どちらを選んでも外部挙動が変わる場合）
4. **連続 Auto-Revert**（同一原因で `main` が 2 回連続破損）

### エスカレーション時の報告フォーマット（人間が 1 分で判断できる形）
人間に判断を求めるとき、AI は必ず以下を添えます：
- **判断が必要な論点（1〜2 行）**
- **選択肢（2〜3 案）と各案のトレードオフ**
- **AI の推奨案とその根拠**
- **承認後に AI が自動で実行する次アクション**

---

## 4. 自律メンテナンス（Nightly / 定期バッチ）

人間の手動保守負荷を下げるため、以下の定常保守も AI + CI で自動化します：

- **夜間ディープ検証（Nightly）**: `PROPTEST_CASES=10000` + カバレッジ計測 + Deno / Bun ESM 互換性検証。クラッシュや反例が見つかった場合、AI が最小再現ケースを `tests/` に追加して修正 PR を自動起票。
- **依存クレート更新**: Renovate / Dependabot でパッチ更新 PR を作成し、CI + `cargo deny` 全通過なら Tier 1 として Auto-Merge（マイナー/メジャー更新は Tier 2）。
- **ドキュメント鮮度チェック**: 定期的にコードと `docs/` の乖離（クレート一覧、エラーコード一覧、リンク切れ）を `xtask` で検査。
