# Yuzu 開発・コントリビューションガイド

Yuzu は **AI 駆動開発（人間介入の最小化）** を前提に、**決定論的な機械検証（CI・Lint・アーキテクチャ適合検査）**と**リスク別の 3 段階自律レベル**で運用します。

## 必読ドキュメント

1. **AI エージェント行動契約**: [`AGENTS.md`](./AGENTS.md)（セッション開始時に最優先で確認）
2. **Git / PR / GitHub Issues 運用**: [`docs/contributing/workflow.md`](./docs/contributing/workflow.md)
3. **ガードレール・ドキュメント＆コメント規約**: [`docs/contributing/standards.md`](./docs/contributing/standards.md)
4. **テスト戦略・CI ゲート**: [`docs/contributing/testing.md`](./docs/contributing/testing.md)
5. **ドキュメント索引と保守ルール**: [`docs/README.md`](./docs/README.md)
6. **アーキテクチャ概要**: [`docs/architecture/overview.md`](./docs/architecture/overview.md)

## 基本フロー（AI / 人間共通）

1. 最新 `main` から `<type>/<scope>-<short-kebab-desc>` ブランチを作成（並列作業は `git worktree`）。
2. 実装・テスト・関連 `docs/` 更新を同一 PR で完了し、ローカル検証を通過させる：
   ```bash
   cargo fmt --all -- --check
   cargo clippy --workspace --all-targets -- -D warnings
   cargo deny check
   cargo xtask arch-check
   cargo test --workspace
   ```
3. Conventional Commits 形式のタイトルで PR を作成する。
   - **Tier 1 / Tier 2**: CI 全ゲート（＋Tier 2 は独立コンテキストの Reviewer AI 承認）通過で Squash & Merge。
   - **Tier 3（仕様・CI/lint・設定変更・リリース）のみ**: `CODEOWNERS` / `tier-gate` により人間承認必須となる。
