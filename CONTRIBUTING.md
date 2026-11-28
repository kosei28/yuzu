# Yuzu 開発・コントリビューションガイド

Yuzu は **AI 駆動開発（人間介入の最小化）** を前提に、**決定論的な機械検証（CI・Lint・アーキテクチャ適合検査）**と**リスク別の 3 段階自律レベル（Auto-Merge）**で運用します。

## 必読ドキュメント

1. **AI エージェント行動契約**: [`AGENTS.md`](./AGENTS.md)（セッション開始時に最優先で確認）
2. **タスク管理（GitHub Issues 正本・自律キュー）**: [`docs/contributing/task-management.md`](./docs/contributing/task-management.md)
3. **Git 運用（自律レベル・Conventional Commits・PR・Auto-Merge）**: [`docs/contributing/git-workflow.md`](./docs/contributing/git-workflow.md)
4. **AI 機械的ガードレール設計**: [`docs/contributing/ai-guardrails.md`](./docs/contributing/ai-guardrails.md)
5. **ドキュメント索引と Same-PR 更新ルール**: [`docs/README.md`](./docs/README.md)
6. **アーキテクチャ・テスト戦略**: [`docs/architecture/overview.md`](./docs/architecture/overview.md) / [`docs/testing/strategy.md`](./docs/testing/strategy.md)

## 基本フロー（AI / 人間共通）

1. 最新 `main` から `<type>/<scope>-<short-kebab-desc>` ブランチを作成（並列作業は `git worktree`）。
2. 実装・テスト・関連 `docs/` 更新を同一 PR で完了し、ローカル検証を通過させる：
   ```bash
   cargo fmt --all -- --check
   cargo clippy --workspace --all-targets -- -D warnings
   cargo xtask arch-check
   cargo nextest run --workspace
   ```
3. Conventional Commits 形式のタイトルで PR を作成し、GitHub Auto-Merge を有効化する。
   - **Tier 1 / Tier 2**: CI 全ゲート（＋Tier 2 は独立 Reviewer AI）通過で自動マージ。
   - **Tier 3（仕様・ADR・ゲート緩和・リリース）のみ**: `CODEOWNERS` / `tier-gate` により自動で `needs-human` となり、人間の承認後に自動マージ。
