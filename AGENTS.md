# AGENTS.md — Yuzu リポジトリ AI エージェント運用契約

本ファイルは、Yuzu リポジトリで作業するすべての AI エージェントが遵守すべき**最優先の行動規約・検証コマンド・参照マップ**です。  
本プロジェクトは **AI 駆動開発（人間介入の最小化）** と **長期保守性・実用的な型健全性** を最優先に運用します。

---

## 1. 最重要原則（Must Follow）

1. **推測で仕様を創作しない**: 言語意味論の正本は [`docs/spec/language-spec.md`](./docs/spec/language-spec.md)。未定義点や仕様判断が必要な論点に遭遇した場合は勝手に暗黙仕様を増やさず、`type:decision` + `needs-human` Issue として人間へエスカレーションする。
2. **クレート依存 DAG を絶対に壊さない**: [`docs/architecture/directory-structure.md`](./docs/architecture/directory-structure.md) の依存方向を厳守する。`rowan` は `yuzu_syntax` のみ、`ariadne` は `yuzu_cli` のみ、`yuzu_ty` ↔ `yuzu_comptime` は `trait ComptimeEngine`（DIP）経由とする。
3. **決定論と安全性の徹底**:
   - `#![forbid(unsafe_code)]`
   - ライブラリクレート内で `std::collections::HashMap` / `HashSet` を直接使用しない（`yuzu_base::FxIndexMap` / `FxIndexSet` を使用）
   - テスト以外で `unwrap()` / `expect()` を使わない（内部不変条件のみ `ice!`）
4. **Anti-Reward-Hacking（絶対禁止）**:
   - テストを通す目的での既存テスト削除・弱体化・`#[ignore]` 追加・正当な理由のない `#[allow(...)]` 追加・エラーの握り潰しを**厳禁**とする。
5. **Same-PR ドキュメント更新**:
   - クレート構成・IR 契約・エラーコード・`yuzu.json`・ABI を変更する場合は、同一 PR 内で該当 `docs/` と `tests/ui/` を更新する。
6. **ドキュメント・コメントの現在真実性と最小限主義（Current-State-Only & Minimal Comments）**:
   - **現在状態のみを記述する**: すべての `docs/`・コードコメント・テスト名・診断メッセージは、**現時点のコードベースおよび言語仕様の真実のみ**を現在形で記述する。
   - **歴史的記述・外部参照の禁止**: 過去の仕様・廃止機能との対比、作業単位・開発プロセス参照（`Slice`, `M0–M6`, `Phase`, `Issue #`, `PR #`, `Bug #`, `Finding #`, `Round`, `Reviewer`, `監査指摘` 等）、リポジトリ外アーティファクトへの参照、および未実装機能の「実装済み」記述を含めない（変更経緯は Git 履歴と PR に委ねる）。
   - **コメントは最小限かつ「Why / Invariant」のみ**: コードを読めば明らかな「What」の言い換え・トークン名や関数名の反復・作業メモを書かず、非自明な不変条件・アルゴリズム制約・微妙な「なぜ（Why）」に限定する。
   - 詳細規約：[`docs/contributing/standards.md`](./docs/contributing/standards.md)

---

## 2. 自律レベルと人間エスカレーション基準

詳細：[`docs/contributing/workflow.md`](./docs/contributing/workflow.md) / [`docs/contributing/standards.md`](./docs/contributing/standards.md)

- **Tier 1（完全自律 Auto-Merge）**: 既定仕様に沿う実装・バグ修正・リファクタ・テスト・通常ドキュメント更新 → CI 全通過で自動マージ。
- **Tier 2（AI クロスレビュー Auto-Merge）**: 複数クレート横断変更・公開 API 変更・`std:*` 変更・既存スナップショットの意味差分 → 独立コンテキストの Reviewer AI 承認＋CI 全通過で自動マージ。
- **Tier 3（人間承認必須・`needs-human`）**:
  - `docs/spec/language-spec.md` の変更、破壊的変更（`!` / `BREAKING CHANGE:`）
  - CI 品質ゲート・ワークスペース lint・`Cargo.toml`・`deny.toml`・`clippy.toml` の変更、既存テスト削除
  - 公開リリース（`vX.Y.Z` タグ）
  - CI 失敗または Reviewer AI 指摘が **3 ラウンド以内** に収束しない場合

> 人間にエスカレーションする際は、必ず **「論点（1〜2 行） / 選択肢とトレードオフ / 推奨案 / 承認後の次アクション」** を簡潔に提示する。

---

## 3. Git / PR 標準ルール

- **`main` への直接コミット・直接 push は禁止**。必ず最新 `main` から `<type>/<scope>-<short-kebab-desc>` ブランチを作成する（並列実行時は `git worktree` を使用）。
- **コミットメッセージ・PR タイトルは Conventional Commits v1.0.0 必須**:
  - 例：`feat(ty): レコード行の Lacks 制約単一化を実装`
  - 許可 `type`: `feat`, `fix`, `refactor`, `perf`, `test`, `docs`, `build`, `ci`, `style`, `chore`, `revert`
  - 許可 `scope`: `base`, `diagnostics`, `syntax`, `hir`, `resolve`, `ty`, `comptime`, `analysis`, `js`, `std`, `driver`, `cli`, `harness`, `spec`, `arch`, `design`, `git`, `ai`, `deps`, `xtask`, `release`, `workspace`
  - フッターに `Spec:` / `Autonomy-Tier:` / `Closes #<NUM>` を適宜記載する。
- **PR の粒度**: 行数上限は設けず、**「1 機能 / 1 サブシステム / 1 垂直スライス（Unit〜UI/E2E まで完結検証できる単位）」** でまとめてよい（不要な細切れ分割を避ける）。ただし **Tier 3（仕様・CI/lint 変更）と大量の Tier 1/2 実装は混ぜない**。
- **マージ方式**: 原則 **Squash and Merge**（Merge Queue / Auto-Merge）。Merge Commit（`--no-ff`）は禁止。
- **タスク管理（GitHub Issues 正本）**: 動的タスクはリポジトリ内に `TODO.md` を作らず **GitHub Issues** に一本化する（詳細：[`docs/contributing/workflow.md`](./docs/contributing/workflow.md)）。
  - 着手時は `status:ready`（`needs-human` なし）かつ他 AI の `status:in-progress` と `area:*` が極力重ならない Issue を選び、`status:in-progress` へ変更してから作業する。
  - 1 Issue = 原則 1 垂直スライス PR とし、PR 本文に `Closes #<NUM>` を記載してマージ時に自動クローズ・後続 Issue を解放させる。
  - 作業中に発見したスコープ外バグ・改善点は現在の PR に混ぜず別 Issue として起票する。

---

## 4. PR 作成前の必須検証コマンド

```bash
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo deny check
cargo xtask arch-check
cargo test --workspace
```

---

## 5. ドキュメント参照マップ（変更箇所に応じて必読）

| 変更領域 | 参照ドキュメント |
| :--- | :--- |
| 全体像・IR 契約・技術選定と設計根拠 | [`docs/architecture/overview.md`](./docs/architecture/overview.md) |
| クレート構成・依存グラフ | [`docs/architecture/directory-structure.md`](./docs/architecture/directory-structure.md) |
| Lexer / Parser (CST) / HIR / 名前解決 | [`docs/design/frontend.md`](./docs/design/frontend.md) |
| 型システム・行多相単一化・不透明型・再帰型 | [`docs/design/type-system.md`](./docs/design/type-system.md) |
| エフェクト・非同期・網羅性 | [`docs/design/effects-and-async.md`](./docs/design/effects-and-async.md) |
| Comptime 評価・特殊化・`std:json` | [`docs/design/comptime.md`](./docs/design/comptime.md) |
| JS コード生成・エフェクト ABI・ランタイム | [`docs/design/codegen-js.md`](./docs/design/codegen-js.md) |
| 診断・CLI・`yuzu.json`・`std:*` | [`docs/design/diagnostics-and-tooling.md`](./docs/design/diagnostics-and-tooling.md) |
| Git / PR / GitHub Issues 運用 | [`docs/contributing/workflow.md`](./docs/contributing/workflow.md) |
| ガードレール・ドキュメント＆コメント規約 | [`docs/contributing/standards.md`](./docs/contributing/standards.md) |
| テスト戦略・Node.js E2E・CI ゲート | [`docs/contributing/testing.md`](./docs/contributing/testing.md) |
