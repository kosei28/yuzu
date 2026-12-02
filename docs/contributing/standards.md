# 開発規約・機械的ガードレール・ドキュメント／コメント規約

本ドキュメントは、Yuzu リポジトリの品質・決定論・長期保守性を守るための機械的ガードレールおよびドキュメント／コメント記述規約を定めます。

---

## 1. 機械的ガードレール（Fitness Functions）

### 1.1 アーキテクチャ適合検査（`cargo xtask arch-check`）
`xtask` がワークスペースメタデータとファイル群を解析し、以下を CI で自動検証します：

1. **クレート依存 DAG 制約**: [`directory-structure.md`](../architecture/directory-structure.md) で許可された依存方向以外の内部クレート依存を禁止する。
2. **外部クレート封じ込め**:
   - `rowan` への直接依存は `yuzu_syntax` のみ許可。
   - `ariadne` への直接依存は `yuzu_cli` のみ許可。
3. **未承認スナップショット検知**: `*.snap.new` の残存を禁止する。
4. **ドキュメントリンク整合**: `docs/` 内の相対 Markdown リンク切れゼロを検証する。
5. **死コードエラー検査**: `yuzu_diagnostics` に宣言された全 `ErrorCode` がいずれかのコンパイラクレートから実際に送出されていることを検証する。
6. **ドキュメント・コメント衛生検査**: ソース・ドキュメント・テストファイル名に履歴的プロセス表現や作業単位参照が混入していないことを検証する。

### 1.2 コンパイラ・Clippy・Cargo Deny 規約
ルート `Cargo.toml` の `[workspace.lints]`、`clippy.toml`、`deny.toml` により以下を `-D warnings` で強制します：

- `#![forbid(unsafe_code)]`（全クレート）
- `clippy::unwrap_used = "deny"` / `clippy::expect_used = "deny"`（テスト除く。到達不能な内部不変条件のみ `yuzu_base::ice!` を使用）
- `clippy::disallowed_types`（`clippy.toml`）：ライブラリクレートでの `std::collections::HashMap` / `HashSet` 直接使用を禁止し、`yuzu_base::FxIndexMap` / `FxIndexSet` を強制
- `clippy::print_stdout = "deny"` / `clippy::print_stderr = "deny"`（`yuzu_cli` 以外）
- `cargo deny check` によるライセンス・重複依存・脆弱性監査

### 1.3 Anti-Reward-Hacking（厳禁事項）
テストや CI を通す目的で以下の操作を行うことを禁止します：

- 既存テストの削除・弱体化・`#[ignore]` の無断追加
- 正当な理由コメントのない `#[allow(...)]` の追加
- エラーの握り潰しやハードコードによるテスト回避
- Tier 3 保護パス（`docs/spec/language-spec.md`, `.github/`, `Cargo.toml`, `deny.toml`, `clippy.toml`）の無承認緩和

### 1.4 モジュール分割の目安
- 1 ファイル 1 責務を基本とし、新規作成・リファクタリング対象のファイルは目安 400〜600 行以内に収まるよう機能単位でモジュール分割する。
- 状態の一時変更（深度カウンタ、スコープ、特殊化フレーム等）は手動の退避・復元ではなく RAII ガードまたは専用コンテキスト構造体で表現し、早期 `return` による不変条件破壊を構造的に防ぐ。

---

## 2. ドキュメント・コメント規約（Current-State-Only & Minimal Comments）

### 2.1 基本原則：現在の真実のみを記述する（Current-State-Only）
すべてのドキュメント（`docs/`, `README.md`, `CONTRIBUTING.md`, `AGENTS.md`）、ソースコードコメント、テスト名、および診断メッセージは、**現時点のコードベースと言語仕様の正確な状態のみ**を現在形で記述します。変更の経緯や議論履歴は Git コミットログと PR に委ねます。

#### 禁止事項
1. **歴史的ナラティブ・過去との比較**:
   - NG: `Previously this used ...`, `Formerly rejected by E0430`, `旧仕様では〜`, `廃止された detach の代わりに〜`
   - OK: 現行の仕様・振る舞いのみを現在形で記述する。
2. **開発プロセス・作業単位・レビュー番号の参照**:
   - NG: `Fix for Issue #32`, `Added in PR #20`, `Slice F`, `M0–M5`, `Phase 2`, `Bug #7`, `Finding #3`, `Round 2`, `Reviewer #6`, `監査指摘 #4`
   - OK: テスト名・コメントは対象となる言語機能や不変条件の名前を直接記述する（例：`e2e_thenable_boxing_and_async_task`）。
3. **リポジトリ外アーティファクトへの参照**:
   - 外部の計画書・チャットログ・一時メモ・存在しないファイルやシンボルへの参照を残さない。
4. **未実装機能の「実装済み」記述**:
   - 未実装の構造体・CLI サブコマンド・ワークフロー・ファイルを現行実装として `docs/` に書かない。動的タスクは GitHub Issues で管理する。

### 2.2 コードコメント規約（Minimal, Why-Only）
コメントは**本当に必要な箇所だけ最小限**に保ちます。

#### 書くべきコメント（Write）
- **非自明な不変条件（Invariant）**: 例「`$ctx` 内の関数値には ABI アダプタを挟めないためコンテナ深度で厳格単一化する」
- **微妙な「なぜ（Why）」**: 例「`$yuzuBox` / `$yuzuUnbox` により ECMAScript の Thenable 同化を防ぐ」「`export const M = {};` を先に宣言してから代入し、循環 `pub use` による TDZ を防ぐ」
- **アルゴリズム・評価順序の制約**: 例「SCC 内の再帰特殊化は単調不動点反復でエフェクトを収束させる」
- **安全境界**: 例「`__proto__` キーは `$yuzuDefine`（`Object.defineProperty`）で定義し、プロトタイプ汚染を防ぐ」

#### 書いてはいけないコメント（Delete）
- **コードの言い換え（"What" コメント）**: `// {`, `// opening "`, `// exact match`, 関数名をそのまま反復するだけのステップ番号コメント
- **自明なアクセサ・コンストラクタへの冗長な rustdoc**: 型シグネチャを読めば明らかな説明の反復（境界条件やクランプ動作など非自明な契約がある場合のみ記述）
- **会話調メモ・感嘆符の多用**: 事実を簡潔・中立な平叙文で記述する

### 2.3 PR 作成時の自己チェック
- [ ] 追加・変更したコメントがすべて非自明な「Why / Invariant」に限定されている
- [ ] ドキュメント・コメント・テスト名・診断メッセージに歴史的対比・作業単位/Issue/PR/Slice/Finding/Round/Reviewer 参照・未実装の虚偽記述がない
- [ ] 変更した挙動・構成・CLI・エラーコードに合わせて該当 `docs/` を同一 PR で更新した
