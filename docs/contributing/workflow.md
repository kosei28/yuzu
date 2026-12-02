# 開発ワークフロー（Git / PR / GitHub Issues）

本ドキュメントは、Yuzu リポジトリにおける自律レベル・Conventional Commits・ブランチ／PR 運用・GitHub Issues によるタスク管理規約を定めます。

---

## 1. リスク別 3 段階自律レベル（Risk-Tiered Autonomy）

すべての変更をリスクと不可逆性に応じて 3 段階に分類し、人間の判断を重要な意思決定のみに限定します。

| レベル | 対象となる変更 | ゲート条件 | マージ |
| :--- | :--- | :--- | :--- |
| **Tier 1** | 既定仕様・既存設計に沿う実装（`feat`, `fix`, `refactor`, `perf`, `test`, `docs`, `style`, `chore`）、通常バグ修正 | CI 全ゲート通過 ＋ 実装 AI セルフチェック | Squash & Merge |
| **Tier 2** | 複数クレート横断変更、クレート間公開 API 変更、`std:*` 変更、既存スナップショットの意味差分、依存のマイナー/メジャー更新 | CI 全ゲート通過 ＋ **独立コンテキストの Reviewer AI 承認** | Squash & Merge |
| **Tier 3** | 1. [`docs/spec/language-spec.md`](../spec/language-spec.md) の仕様変更・破壊的変更（`!` / `BREAKING CHANGE:`）<br>2. CI 品質ゲート・`.github/workflows/`・`Cargo.toml`・`deny.toml`・`clippy.toml` の変更、既存テスト削除・`#[ignore]` 追加<br>3. 公開リリース（`vX.Y.Z` タグ発行）<br>4. CI 失敗または Reviewer AI 指摘が 3 ラウンド以内に収束しない場合 | CI 全ゲート通過 ＋ 独立 Reviewer AI 確認 ＋ **人間の承認** | 人間承認後に Squash & Merge |

`.github/CODEOWNERS` および `.github/workflows/tier-gate.yml` により、Tier 3 保護パスや `!` 付き PR タイトルは機械的に検知されます。

---

## 2. コミットメッセージ・PR タイトル規約（Conventional Commits v1.0.0）

すべてのコミットおよび PR タイトルは [Conventional Commits 1.0.0](https://www.conventionalcommits.org/ja/v1.0.0/) に準拠し、`tier-gate.yml` で機械検証します。

```text
<type>[optional (<scope>)][optional !]: <description>

[optional body]

[optional footer(s)]
```

- **ヘッダ**: `type` / `scope` は小文字 ASCII、`description` は簡潔な日本語（末尾の「。」なし、型名・識別子は英語のまま）、目安 72 文字以内。
- **許可 `type`**: `feat`, `fix`, `refactor`, `perf`, `test`, `docs`, `build`, `ci`, `style`, `chore`, `revert`
- **許可 `scope`**:
  - クレート: `base`, `diagnostics`, `syntax`, `hir`, `resolve`, `ty`, `comptime`, `analysis`, `js`, `std`, `driver`, `cli`, `harness`
  - 横断領域: `spec`, `arch`, `design`, `git`, `ai`, `deps`, `xtask`, `release`, `workspace`
- **フッター**: `Spec: §3.2`, `Closes #<NUM>`, `Refs #<NUM>`, `Autonomy-Tier: 1 | 2 | 3`, `BREAKING CHANGE: <内容>`

---

## 3. ブランチ・PR・マージ運用

1. **Trunk-Based**: 常設ブランチは `main` のみ。`main` への直接コミット・直接 push は禁止。
2. **ブランチ命名**: `<type>/<scope>-<short-kebab-desc>`（並列作業時は `git worktree` を使用）。
3. **PR 粒度（検証完結スライス単位）**:
   - 行数上限は設けず、**Unit〜UI / E2E まで単独で完結検証できる 1 機能 / 1 サブシステム / 1 垂直スライス**を 1 PR とする。
   - **Tier 3（仕様・CI/lint 変更）と大量の Tier 1/2 実装は混ぜない**。
4. **自律修正の上限**: CI 失敗または Reviewer AI からの指摘に対する修正ループは **最大 3 ラウンド**まで。3 ラウンド以内に収束しない場合は `needs-human` でエスカレーションする。
5. **マージ方式**: 原則 **Squash and Merge**（マージ後ブランチ削除）。Merge Commit（`--no-ff`）は禁止。
6. **独立 Reviewer AI の監査観点（Tier 2 以上）**:
   - 実装セッションから独立したコンテキストで差分を監査し、仕様準拠・Anti-Reward-Hacking・健全性エッジケース・クレート責務境界・コメント/ドキュメント規約準拠を判定する。

---

## 4. タスク管理（GitHub Issues 正本）

動的タスクはリポジトリ内に `TODO.md` を作らず **GitHub Issues** に一本化します。原則 **1 Issue = 1 検証完結スライス PR** とします。

### ラベル体系（5 軸）

| 軸 | ラベル一覧 | 排他性 | 用途 |
| :--- | :--- | :---: | :--- |
| **状態** | `status:blocked`, `status:ready`, `status:in-progress`, `status:in-review` | 排他 | AI キュー制御・重複着手防止 |
| **人間介入** | `needs-human` | 独立 | Tier 3 承認待ち・仕様判断待ち・エスカレーション |
| **自律レベル** | `tier:1`, `tier:2`, `tier:3` | 排他 | 適用される自律レベル |
| **種別** | `type:feat`, `type:fix`, `type:refactor`, `type:test`, `type:docs`, `type:decision`, `type:chore` | 排他 | タスク分類 |
| **領域** | `area:base`, `area:diagnostics`, `area:syntax`, `area:hir`, `area:resolve`, `area:ty`, `area:comptime`, `area:analysis`, `area:js`, `area:std`, `area:driver`, `area:cli`, `area:spec`, `area:ci` | 複数可 | 並列作業時の競合領域判定 |

### 依存管理と着手プロトコル
- 前提 Issue がある場合は本文に `Depends on #<NUM>` / `Blocked by #<NUM>` を記載し、`status:blocked` を付与する（全依存クローズ時に `.github/workflows/issue-sync.yml` または手動更新で `status:ready` へ遷移）。
- 着手時は `status:ready`（`needs-human` なし）かつ他の `status:in-progress` Issue と `area:*` が極力重ならない Issue を選び、`status:in-progress` へ変更する。
- PR 本文に `Closes #<NUM>` を記載してマージ時に自動クローズする。
- 作業中に発見したスコープ外の不具合・改善点は現在の PR に混ぜず別 Issue として起票する。

### 人間エスカレーション時の必須フォーマット
`needs-human` で人間に判断を仰ぐ際は、必ず以下を簡潔に提示する：
1. **論点（1〜2 行）**
2. **選択肢とトレードオフ**
3. **推奨案とその根拠**
4. **承認後の次アクション**
