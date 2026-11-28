# タスク管理ガイドライン（GitHub Issues 正本・AI 自律運用）

本ドキュメントは、AI 駆動開発（人間介入の最小化＋並列実行）を前提とした Yuzu リポジトリのタスク管理規約（正本定義・粒度・ラベル体系・依存管理・AI 着手プロトコル・自動化）を定めます。

---

## 1. 基本方針（Single Source of Truth）

1. **動的タスクの正本は GitHub Issues に一本化する**:
   - リポジトリ内に `TODO.md` やタスク進捗表を持たない（二重管理の防止、および複数 AI 並列実行時のマージコンフリクト回避）。
   - リポジトリの [`docs/architecture/overview.md`](../architecture/overview.md) は静的な大枠マイルストーン（M0〜M5）定義のみを保持し、実行単位のタスクと進捗状態はすべて GitHub Issues / Milestones で管理する。
2. **1 Issue = 1 検証完結スライス（= 原則 1 PR）**:
   - [`git-workflow.md`](./git-workflow.md) の PR 粒度方針と一致させ、過度な細切れ Issue（「構造体定義だけ」等）は作らない。
   - **Unit〜UI / E2E テストまで単独で完結検証できる 1 機能 / 1 サブシステム単位**で 1 Issue を切る。
3. **人間が見るべき受信箱は 1 つだけ**:
   - 人間の日常確認対象は **`is:open label:needs-human`** のみとする。通常のタスク分解・着手・実装・レビュー・クローズはすべて AI と GitHub 機能で自律循環させる。

---

## 2. GitHub Milestones とラベル体系

### 2.1 Milestones
[`overview.md`](../architecture/overview.md#6-段階的実装マイルストーンロードマップ指針) と 1 対 1 に対応させます：

- `M0: 基盤整備`
- `M1: コア言語最小縦貫`
- `M2: 行多相・バリアント・不透明型`
- `M3: エフェクト・非同期・FFI`
- `M4: Comptime・標準ライブラリ`
- `M5: 開発体験の深化`

### 2.2 ラベル体系（直交・機械解析可能）

不要なラベル増殖を防ぎ、以下の 5 軸のみを使用します。

| 軸 | ラベル一覧 | 排他性 | 用途 |
| :--- | :--- | :---: | :--- |
| **状態** | `status:blocked`, `status:ready`, `status:in-progress`, `status:in-review` | 排他（常に 1 つ） | AI キュー制御・重複着手防止 |
| **人間介入** | `needs-human` | 独立フラグ | Tier 3 承認待ち・仕様判断待ち・3 ラウンド未収束エスカレーション |
| **自律レベル** | `tier:1`, `tier:2`, `tier:3` | 排他（常に 1 つ） | [`git-workflow.md`](./git-workflow.md) の自律レベルと一致 |
| **種別** | `type:feat`, `type:fix`, `type:refactor`, `type:test`, `type:docs`, `type:decision`, `type:chore` | 排他（常に 1 つ） | タスク分類（`type:decision` は仕様・ADR の意思決定専用） |
| **領域** | `area:base`, `area:diagnostics`, `area:syntax`, `area:hir`, `area:resolve`, `area:ty`, `area:comptime`, `area:analysis`, `area:js`, `area:std`, `area:driver`, `area:cli`, `area:spec`, `area:ci` | 複数可 | Conventional Commits の `scope` と統一。並列 AI の競合領域判定に利用 |

---

## 3. タスク状態遷移と依存 DAG 管理

```mermaid
stateDiagram-v2
    [*] --> blocked: 依存 Issue あり / 仕様未確定
    [*] --> ready: 依存なし
    blocked --> ready: 依存 Issue 全クローズ (issue-sync 自動遷移)
    ready --> in_progress: AI が排他クレーム
    in_progress --> in_review: PR 作成 (Closes #N)
    in_progress --> ready: セッション中断 / Stale 回収
    in_review --> Closed: Auto-Merge 完了 (GitHub 自動クローズ)
    in_progress --> needs_human: 仕様曖昧 / 3 ラウンド未収束
    in_review --> needs_human: Tier 3 昇格 / Reviewer エスカレーション
    needs_human --> ready: 人間が判断・方針確定
    needs_human --> Closed: 人間が Approve してマージ / 却下
```

### 依存関係の記述規約（`Depends on`）
- Issue 本文の `## Dependencies` セクションに、前提となる Issue を **`Depends on #12`**（1 行 1 件）の固定形式で列挙する。
- 依存先が 1 件でも Open の間は `status:blocked` を付与し、AI は着手しない。
- GitHub Actions（`.github/workflows/issue-sync.yml`）が Issue クローズイベントをトリガに、その Issue を `Depends on` していた後続 Issue の依存残数を再評価し、**全依存がクローズされた時点で自動的に `status:blocked` → `status:ready` へ遷移**させる。
- **Tier 3 判断の分離**: 仕様変更（[`language-spec.md`](../spec/language-spec.md)）や ADR 承認は `type:decision` + `tier:3` + `needs-human` の独立 Issue として切り出し、関連する実装 Issue から `Depends on #...` で参照する（無関係な実装タスクが止まらないようにするため）。

---

## 4. AI 実行可能な標準 Issue テンプレート（`.github/ISSUE_TEMPLATE/`）

AI が追加の人間ヒアリングなしでそのまま実装・検証・PR 作成まで完走できるよう、以下の 3 テンプレートを用意します。

### 4.1 実装タスク（`task.yml`）

```markdown
## Goal
<!-- この垂直スライスで達成する機能・修正を 1〜3 行で記述 -->

## References
- Spec: <!-- 例: docs/spec/language-spec.md §3.2 -->
- Design: <!-- 例: docs/design/type-system.md §3 -->
- ADR: <!-- 例: ADR-0003 -->

## Dependencies
<!-- なければ "None"。依存がある場合は 1 行 1 件で固定形式記述 -->
- Depends on #12

## Scope
- 対象クレート: <!-- 例: yuzu_ty, yuzu_diagnostics -->
- 想定 Autonomy-Tier: Tier 1 | Tier 2 | Tier 3

## Acceptance Criteria (Done の定義)
- [ ] コア実装（設計書の不変条件を満たす）
- [ ] 単体テスト / Property テスト追加
- [ ] `tests/ui/`（正常系・エラーコード異常系）または `tests/e2e/`（Node.js 実行）追加
- [ ] 該当 `docs/` 更新（Same-PR ルール）
- [ ] `cargo fmt` / `clippy` / `xtask arch-check` / `nextest` / `e2e` 全通過
```

### 4.2 仕様・設計判断（`decision.yml` — 自動で `type:decision`, `tier:3`, `needs-human`）

```markdown
## 論点（1〜2 行）
<!-- 判断が必要な仕様・設計上の問い -->

## 選択肢とトレードオフ
- **案 A**: ...（メリット / デメリット）
- **案 B**: ...（メリット / デメリット）

## AI 推奨案と根拠
<!-- 推奨する案と、健全性・保守性観点の根拠 -->

## 承認後の自動次アクション
<!-- 人間が回答・Approve した直後に AI が自動実行する変更（docs 更新・後続 Issue 解放等） -->
```

### 4.3 バグ・Auto-Revert 追跡（`bug.yml`）
- 最小再現 `.yuzu` スニペット（または `proptest` 反例シード）、期待挙動と実際挙動、失敗コマンド、関連 Revert PR（あれば）を必須記載とする。

---

## 5. AI エージェントの自律タスク運用プロトコル

### 5.1 マイルストーン開始時の自動タスク分解
新しいマイルストーン（例：`M1`）へ移行する際、AI が以下を自律実行します：
1. `docs/architecture/overview.md` と該当 `docs/design/*.md` を読み込み、**垂直スライス単位の Issue 一覧と依存 DAG** を設計する。
2. 該当 Milestone に紐づく Issue 群を `gh issue create` で起票し、依存がない先頭群に `status:ready`、依存ありに `status:blocked` を設定する。
3. 仕様の未定義・判断が必要な論点がブロッカーになる場合のみ `type:decision` + `needs-human` Issue を起票して人間へ提示する（他に着手可能な `status:ready` タスクは並行して進める）。

### 5.2 タスク取得と並列排他クレーム（競合防止）
複数 AI が並列に動く場合、同じ Issue や同じクレートを同時に触ってコンフリクトしないよう以下を徹底します：

```bash
# 1. 着手可能な Issue を取得（優先: 現行 Milestone かつ status:ready かつ needs-human なし）
gh issue list --state open --label "status:ready" --search "-label:needs-human" --milestone "M1"

# 2. 現在他の AI が作業中の area:* を確認し、極力クレートが重ならない Issue を選択
gh issue list --state open --label "status:in-progress"

# 3. 排他クレーム（ラベル付け替え + 作業宣言コメント）
gh issue edit <NUM> --remove-label "status:ready" --add-label "status:in-progress"
gh issue comment <NUM> --body "Claimed by AI agent (branch: feat/syntax-lexer)"
```

### 5.3 PR 連携・完了・スコープ外課題の分離
- PR 本文に **`Closes #<NUM>`** を記載し、PR 作成と同時に Issue ラベルを `status:in-progress` → `status:in-review` へ更新する。
- PR が Merge Queue で Auto-Merge されると、GitHub が Issue を自動クローズし、`issue-sync.yml` が依存していた後続 Issue を自動で `status:ready` へ解放する。
- **スコープ外課題の鉄則**: 作業中に見つけた別領域のバグや改善点は、現在の PR に混ぜず**即座に新規 Issue として起票**（`status:ready`）し、現在のタスク完了に集中する。

### 5.4 中断タスクの自動回収（Stale Recovery）
AI セッションの異常終了やタイムアウトで `status:in-progress` のまま放置された Issue を防ぐため、定期ワークフロー（`issue-sync.yml` のスケジュール実行）で**紐づく Open PR がなく一定時間（例：24 時間）更新のない `status:in-progress` Issue を自動で `status:ready` へ差し戻し**、別セッションの AI が引き継げるようにします。
