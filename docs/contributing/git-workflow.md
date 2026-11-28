# Git 運用ガイドライン（AI 駆動開発・Conventional Commits 準拠）

本ドキュメントは、**AI エージェント主導の自律開発（人間介入の最小化）**を前提とした Yuzu リポジトリの Git 運用（自律レベル・Conventional Commits・ブランチ・PR・自動レビュー・Auto-Merge・自動復旧）を定めます。

人間による全 PR 目視レビューをボトルネックにするのではなく、**「決定論的な機械検証（CI + アーキテクチャ適合検査）」「独立コンテキストによる AI クロスレビュー」「リスク別の 3 段階自律レベル」**によって、人間の判断を本当に重要な意思決定のみに限定します。

---

## 1. 自律レベルと人間介入の最小化（Risk-Tiered Autonomy）

すべての変更をリスクと不可逆性に応じて 3 段階に分類し、**Tier 1・Tier 2 は人間の承認なしで自動マージ**します。

| レベル | 対象となる変更 | ゲート条件 | マージ | 人間の介入 |
| :--- | :--- | :--- | :--- | :--- |
| **Tier 1: 完全自律** | 既存仕様・既存設計に沿う実装（`feat`, `fix`, `refactor`, `perf`, `test`, `docs`, `style`, `chore`）、通常バグ修正、依存のパッチ更新 | CI 全ゲート通過 ＋ 実装 AI セルフチェック | **Auto-Merge**（Squash） | **なし** |
| **Tier 2: AI 相互検証自律** | 複数クレート横断リファクタ、クレート間公開 API 変更、`std:*` 実装変更、既存スナップショットの仕様差分を伴う更新、依存のマイナー/メジャー更新 | CI 全ゲート通過 ＋ **独立コンテキストの Reviewer AI 承認** | **Auto-Merge**（Squash） | **なし**（Reviewer AI が上限回数内に収束せずエスカレーションした場合のみ） |
| **Tier 3: 人間ゲート必須** | 以下の**不可逆・高リスク領域のみ**：<br>1. `docs/spec/language-spec.md` の仕様変更・破壊的変更（`!` / `BREAKING CHANGE`）<br>2. `docs/adr/` の新規採用・覆し<br>3. CI 品質ゲート・ブランチ保護・`deny.toml`・ワークスペース lint の**緩和**、既存テストの削除・`#[ignore]` 追加<br>4. 公開リリース（`vX.Y.Z` タグ発行）・外部認証/セキュリティ設定 | CI 全ゲート通過 ＋ 独立 Reviewer AI 確認 ＋ **人間の Approve** | 人間 Approve 後に **Auto-Merge** | **あり（最小限の意思決定点）** |

> **すり抜け防止（機械強制）**: 自律レベルの判定は AI の自己申告に委ねず、CI のパスフィルタおよび `.github/CODEOWNERS` により Tier 3 該当パス・`!` 付き PR・テスト削除を**機械的に検知して人間承認必須へ自動昇格**させます（詳細は [`ai-guardrails.md`](./ai-guardrails.md)）。

---

## 2. コミットメッセージ規約（Conventional Commits v1.0.0）

すべてのコミットおよび PR タイトルは [Conventional Commits 1.0.0](https://www.conventionalcommits.org/ja/v1.0.0/) に準拠し、CI で機械検証します。

### 2.1 基本フォーマット

```text
<type>[optional (<scope>)][optional !]: <description>

[optional body]

[optional footer(s)]
```

- **ヘッダ（1 行目）**:
  - `type` と `scope` は小文字 ASCII のみ。
  - `description` は **簡潔な日本語（末尾の句点「。」なし）** を基本とし、型名・識別子・仕様用語はそのまま英語表記する（将来英語統一へ切り替える場合も `type`/`scope` 規則は不変）。
  - 目安 72 文字以内。
- **本文（Body）**:
  - AI 自身が後続セッションで履歴から設計意図（Why）を復元できるよう、**変更理由・不変条件への影響・検討した制約**を簡潔に残す。
- **トレーサビリティ用フッター（AI 運用標準）**:
  - `Spec: §3.2` / `ADR: ADR-0003`（仕様・設計根拠への自動参照）
  - `Closes #123` / `Refs #45`（Issue 紐付け）
  - `Autonomy-Tier: 1 | 2 | 3`（適用された自律レベル）
  - `BREAKING CHANGE: <変更内容と移行方法>`（破壊的変更時必須。ヘッダに `!` も付与）

### 2.2 許可する `type` 一覧

| `type` | 用途 | SemVer 影響 |
| :--- | :--- | :--- |
| `feat` | 新機能追加（言語機能・診断強化・CLI・標準ライブラリ） | MINOR |
| `fix` | バグ修正・型健全性不具合修正・誤診断修正 | PATCH |
| `refactor` | 外部挙動を変えない内部構造の改善 | なし |
| `perf` | コンパイル速度・メモリ・生成 JS 性能の改善 | PATCH |
| `test` | テスト（Unit / Snapshot / UI / Property / E2E）のみの追加・修正 | なし |
| `docs` | ドキュメント・仕様書・ADR・コメントのみの変更 | なし |
| `build` | `Cargo.toml`・ワークスペース構成・ビルドシステム・依存更新 | なし |
| `ci` | GitHub Actions・品質ゲート・自動レビュー設定の変更 | なし |
| `style` | 意味に影響しない整形（`rustfmt` 等） | なし |
| `chore` | 上記以外の開発補助・自動化メンテナンス | なし |
| `revert` | 過去コミットの取り消し（自動復旧 PR でも使用） | 状況による |

### 2.3 Yuzu 固有の `scope` 一覧

`scope` は Cargo クレートおよびドキュメント構成と 1 対 1 に対応させます。

- **コンパイラクレート**: `base`, `diagnostics`, `syntax`, `hir`, `resolve`, `ty`, `comptime`, `analysis`, `js`, `std`, `driver`, `cli`, `harness`
- **ドキュメント・横断領域**: `spec`, `arch`, `design`, `adr`, `git`, `ai`, `deps`, `xtask`, `release`
- **複数領域にまたがる変更**: 最も中心的な 1 スコープを選ぶか、`scope` を省略する。

### 2.4 コミットメッセージ例

```text
# Tier 1 例
feat(syntax): ネスト可能なブロックコメントの字句解析を実装

仕様 §2.1 に従い深度カウンタで /* /* */ */ を受理し、EOF 到達時の
未終端ブロックコメントをエラー回復付きで診断するよう実装した。

Spec: §2.1
Autonomy-Tier: 1
```

```text
# Tier 3（破壊的変更）例
feat(ty)!: オープンレコード行への重複フィールドスプレッドを禁止

JS プレーンオブジェクトのキー一意性と型健全性を守るため、
行変数 `..R` へのフィールド追加時に Lacks 制約 `R \ field` を必須化した。

BREAKING CHANGE: 既に同名フィールドを持つレコードを `{ k: T, ..R }` 返却関数へ
直接渡すコードは型エラー E0311 となる。

ADR: ADR-0003
Spec: §3.2
Autonomy-Tier: 3
```

---

## 3. ブランチ戦略（AI 並列実行対応 Trunk-Based）

常設ブランチは **`main` のみ** とし、長期ブランチ（`develop` 等）は作りません。複数の AI エージェント／セッションが並列にタスクを遂行できる構成にします。

```mermaid
flowchart LR
    M1["main (Always Green)"] --> W1["worktree 1: feat/syntax-lexer"]
    M1 --> W2["worktree 2: feat/base-interner"]
    W1 -->|"CI + AI Review -> Merge Queue"| M2["main"]
    W2 -->|"Auto Rebase + Merge Queue"| M3["main"]
    M3 -.->|"万一赤なら自動復旧"| RV["revert/auto-xxx -> main"]
```

### 3.1 ブランチ命名規約

- 形式：`<type>/<scope>-<short-kebab-desc>` または `<type>/<issue-id>-<short-kebab-desc>`
- 小文字英数字・ハイフン `-`・スラッシュ `/` のみ使用（日本語・スペース・大文字禁止）。
- 例：`feat/syntax-nested-comments`, `fix/ty-lacks-merge`, `test/e2e-unhandled-rejection`, `revert/auto-e3f1a2c`
- **並列実行時の作業分離**: 複数タスクを同時に進める AI は必ず **`git worktree`**（または独立クローン）を使用し、同一作業ディレクトリの競合を防ぐ。

### 3.2 `main` ブランチ保護とゼロ人間ボトルネック設定

GitHub Branch Rulesets で以下を設定します：

1. **全アクター（AI 含む）に対して `main` への直接 push・force push・削除を禁止**（必ず PR + CI ゲートを通過させる）。
2. **必須ステータスチェック全通過**: `fmt`, `clippy`, `deny`, `arch-check`, `nextest`, `proptest`, `e2e`, `pr-title-lint`, `tier-gate`。
3. **人間 Approve 要件の切り分け**:
   - リポジトリ全体の一律「人間 1 Approve 必須」は**設定しない**（人間がボトルネックになるため）。
   - 代わりに **`.github/CODEOWNERS` ＋ `tier-gate` CI ワークフロー**で、Tier 3 該当変更のみ人間 Approve を必須にする。
4. **GitHub Auto-Merge ＋ Merge Queue を有効化**し、マージ後ブランチ自動削除を ON にする。

---

## 4. AI 駆動 PR ライフサイクル

```mermaid
flowchart TD
    Task["1. タスク受領 (Issue / マイルストーン)"] --> Branch["2. 最新 main から短命ブランチ作成"]
    Branch --> Impl["3. 実装 AI: 実装 + テスト + 関連 docs 更新 (Same-PR)"]
    Impl --> LocalCheck["4. ローカル検証 (fmt / clippy / arch-check / nextest / e2e)"]
    LocalCheck -->|"失敗"| Impl
    LocalCheck -->|"通過"| OpenPR["5. PR 作成 (Conventional タイトル + 構造化本文 + Auto-Merge 設定)"]
    OpenPR --> CI["6. CI 全ゲート + tier-gate 自動判定"]
    CI -->|"失敗 (上限 3 回まで自律修正)"| Impl
    CI -->|"通過"| TierBranch{"判定された Tier"}
    TierBranch -->|"Tier 1"| MergeQ["9. Merge Queue -> Squash & Merge (自動完了)"]
    TierBranch -->|"Tier 2"| AIRev["7. 独立 Reviewer AI による監査"]
    AIRev -->|"[must] 指摘 (上限 3 ラウンド)"| Impl
    AIRev -->|"承認"| MergeQ
    AIRev -->|"収束不可 / 仕様曖昧"| Escalate["8. needs-human ラベル付与して人間へエスカレーション"]
    TierBranch -->|"Tier 3"| Escalate
    Escalate -->|"人間が Approve / 判断"| MergeQ
```

### 4.1 PR の粒度方針（AI 駆動開発向け：検証完結スライス単位）

従来の人間レビュー前提の「300〜500 行上限」は、AI 駆動開発では不要な PR 分割・CI 待ち・中間スタブ乱立を招き開発効率を落とすため**撤廃**します。代わりに**「単独でテストまで完結検証できる機能・サブシステム単位」**を基本粒度とします。

- **推奨粒度**: **1 機能 / 1 サブシステム / 1 垂直スライス（Unit + UI + E2E まで完結）**
  - 例：「M0 ワークスペース＋基盤クレート＋CI 構築」「Lexer + Lossless CST Parser 一式」「レコード行多相単一化 + Lacks + Property/UI テスト」「`Task` Must-Use 解析 + テスト」「`std:json` Comptime 展開 + E2E」などは、それぞれ 1 PR（数千行規模になっても可）で完結させてよい。
- **PR を分割すべき 3 つの実務境界**（行数ではなく以下で判断）：
  1. **Tier 3（人間承認必須）の分離**: 仕様変更（`language-spec.md`）・ADR・CI/lint 変更と、大量の Tier 1/2 実装を同一 PR に混ぜない（混ぜると実装全体が人間待ちで止まり、人間の確認負荷も上がる）。
  2. **無関係な関心事の分離**: 互いに独立した別機能や無関係なバグ修正は混ぜず、`git revert` 単位を明確に保つ。
  3. **並列作業の非競合化**: 複数 AI を並列実行する場合は、担当クレート／機能領域が重ならない単位で PR を切る。
- **大きめ PR のブランチ内整理**: 1,000 行を超えるような PR では、作業ブランチ内のコミットを論理フェーズ単位（例：`feat(ty): 行表現を追加` → `feat(ty): Lacks 単一化を実装` → `test(ty): UI/Property テストを追加`）で区切っておくと、AI 自身の途中ロールバックや Reviewer AI の段階監査が高速・高精度になる（マージ時は Squash and Merge、または整理済みなら Rebase and Merge）。

### 4.2 実装 AI の行動ルール
- **検証完結主義**: 使い手のない未接続コードだけの中途半端な細切れ PR は作らず、UI テストや E2E テストまで通る完結した単位で PR を出す。
- **Same-PR ドキュメント更新**: クレート構成・IR・エラーコード・設定スキーマを変更したら、同一 PR で該当 `docs/` と `tests/ui/` を更新する。
- **自律リトライ上限**: CI 失敗または Reviewer AI からの `[must]` 指摘に対する自動修正ループは **最大 3 ラウンド**まで。3 ラウンド以内に解決できない場合、無意味な試行錯誤（およびテストの改ざん）を防ぐため即座に **`needs-human`** ラベルを付与し、失敗原因と選択肢を構造化サマリして人間に委ねる。
- **仕様の曖昧点に遭遇した場合**: 推測で暗黙仕様を増やさず、GitHub Issues に `type:decision` + `needs-human`（Tier 3）として論点と選択肢（推奨案付き）を提示し、合意後に [`language-spec.md`](../spec/language-spec.md) へ反映する。

### 4.3 独立 Reviewer AI の監査観点（Tier 2 以上）
実装 AI と**同一会話コンテキストを共有しない独立セッション**で PR 差分を監査し、以下を判定します：

1. **仕様・ADR 準拠**: `docs/spec/` や `docs/adr/` の不変条件を破っていないか。
2. **Anti-Reward-Hacking（テスト誤魔化し検知）**: テストを通すためだけに `#[allow(...)]`・`#[ignore]`・エラー握り潰し・期待値改ざん・ハードコードをしていないか。
3. **健全性エッジケース**: 不透明型境界、Lacks 制約、再帰型、Unhandled Rejection、決定性（`IndexMap` 使用）の漏れがないか。
4. **保守性**: クレート責務の越境、重複コードの放置、不必要な外部依存追加がないか。

### 4.4 標準 PR テンプレート（`.github/pull_request_template.md`）

機械解析しやすい定型構造を採用します：

```markdown
## Summary
<!-- 1〜3 行で Why / What を簡潔に記述 -->

## Metadata
- **Autonomy-Tier**: Tier 1 | Tier 2 | Tier 3
- **Spec / ADR / Issue**: <!-- 例: docs/spec/language-spec.md §3.2, ADR-0003, Closes #12 -->
- **Breaking Change**: No | Yes（Yes の場合は理由と移行方法を明記）

## Changes
- 

## Verification
- [ ] `cargo fmt --all -- --check`
- [ ] `cargo clippy --workspace --all-targets -- -D warnings`
- [ ] `cargo xtask arch-check`
- [ ] `cargo nextest run --workspace`
- [ ] Node.js E2E（該当する場合）

## Guardrail Self-Check
- [ ] 既存テストの削除・弱体化・`#[ignore]` 追加をしていない
- [ ] 新規 `#[allow(...)]` や `unsafe` を正当な理由なく追加していない
- [ ] 仕様・IR・エラーコード変更に伴い関連 `docs/` を同一 PR で更新した
```

---

## 5. マージ戦略と自動リカバリ

### 5.1 マージ方式

| 方式 | 扱い | 理由 |
| :--- | :--- | :--- |
| **Squash and Merge（Merge Queue 経由）** | **デフォルト（原則すべてこれ）** | 1 PR = 1 Conventional Commit の直線履歴を維持し、`git bisect`・`git revert`・並列 PR 間の結合テスト・CHANGELOG 自動生成を 100% 機械運用できる。 |
| **Rebase and Merge** | 例外（明示指定時のみ） | 全コミットが単体でビルド・テスト通過かつ Conventional Commits 準拠の場合のみ。 |
| **Create a Merge Commit** | **禁止** | 非線形履歴は自動 bisect や自動 revert の障害になるため。 |

- **最新 `main` 追従**: Merge Queue 有効時は GitHub 側が最新 `main` と結合検証する。ブランチ上で手動/AI 追従する場合は `git fetch origin && git rebase origin/main && git push --force-with-lease` を使用（レビュー進行中の人間コメントがある Tier 3 PR のみ `git merge origin/main` を使用）。

### 5.2 `main` 破損時の自動リカバリ（Auto-Revert）
万が一マージ後や夜間テスト（長時間 `proptest` / Deno・Bun 互換テスト）で `main` が失敗した場合：
1. CI 失敗検知フックにより、AI が原因コミットを特定して **`revert: <元ヘッダ>`** PR を自動起票（Tier 1 扱いで即座に Auto-Merge し `main` をグリーンへ戻す）。
2. 続けて再現テスト（最小リプロ）を `tests/` に追加した修正 PR を自律作成する。
3. 同一原因の revert が 2 回連続した場合は `needs-human` で人間へエスカレーションする。

---

## 6. バージョニングとリリース

- **Semantic Versioning 2.0.0** に準拠し、Conventional Commits 履歴から `CHANGELOG.md` と次期バージョンを自動算出する（例：`release-plz` または `git-cliff`）。
- **リリース PR 作成までは完全自動**：`main` の蓄積変更からリリース準備 PR（`chore(release): vX.Y.Z をリリース`）を自動生成・更新する。
- **公開リリースのみ Tier 3（人間 1 クリック承認）**：人間がそのリリース PR を Approve してマージすると、CI が自動で Annotated Tag（`vX.Y.Z`）発行・GitHub Release 公開を行う。
