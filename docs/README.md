# Yuzu ドキュメント索引・運用ガイド

本ディレクトリは、Yuzu 言語およびコンパイラ実装に関するすべての公式ドキュメントを管理します。  
ドキュメント自体もコードと同様に保守対象として扱い、**「仕様（What）」「構造と方針（Architecture）」「詳細設計（How）」「検証（Testing）」「開発・Git 運用（Contributing）」「意思決定理由（Why）」**の 6 層に分離しています。

## ディレクトリ構成

```text
docs/
├── README.md                        # 本ファイル（全体目次・運用ルール）
├── spec/                            # 【What】言語仕様の正本
│   └── language-spec.md             # Yuzu プログラミング言語仕様書
├── architecture/                    # 【Structure】全体像・技術選定・構成規約
│   ├── overview.md                  # コンパイラ全体アーキテクチャ・IR 階層
│   ├── tech-stack.md                # Rust クレート・外部ツール選定
│   └── directory-structure.md       # ワークスペース・クレート依存・ディレクトリ構造
├── design/                          # 【How】サブシステム別の詳細設計
│   ├── frontend.md                  # Lexer / Parser (CST) / HIR / 名前解決
│   ├── type-system.md               # 型表現・行多相単一化・不透明型・再帰型
│   ├── effects-and-async.md         # Ask/Throw・async/Task Must-Use・網羅性検査
│   ├── comptime.md                  # CTFE・型リフレクション・特殊化・std:json 展開
│   ├── codegen-js.md                # JS IR・ESM 生成・エフェクト ABI・ランタイム表現
│   └── diagnostics-and-tooling.md   # 診断設計・CLI・yuzu.json・標準ライブラリ・LSP 展望
├── testing/                         # 【Verification】品質保証・健全性検証
│   └── strategy.md                  # 多層テスト戦略・仕様トレーサビリティ・CI
├── contributing/                    # 【Process】AI 駆動開発プロセス・Git/タスク運用
│   ├── git-workflow.md              # 3 段階自律レベル・Conventional Commits・PR・Auto-Merge
│   ├── task-management.md           # GitHub Issues 正本・ラベル体系・依存 DAG・AI 排他クレーム
│   └── ai-guardrails.md             # 機械的ガードレール・Anti-Reward-Hacking・エスカレーション基準
└── adr/                             # 【Why】重要な設計判断の記録
    ├── README.md                    # ADR 運用ルールと一覧
    ├── 0001-multi-crate-query-ready-architecture.md
    ├── 0002-lossless-cst-with-arena-hir.md
    ├── 0003-remy-row-unification-with-lacks.md
    ├── 0004-interleaved-comptime-specialization.md
    └── 0005-effect-abi-and-js-runtime-strategy.md
```

## 目的別の読み方

- **初めてプロジェクトに参加するとき**
  1. [言語仕様書](./spec/language-spec.md) で言語の全体像を把握する
  2. [全体アーキテクチャ](./architecture/overview.md) と [ディレクトリ構造](./architecture/directory-structure.md) でクレート境界を理解する
  3. [AGENTS.md](../AGENTS.md)、[Git 運用ガイドライン](./contributing/git-workflow.md)、[AI 機械的ガードレール](./contributing/ai-guardrails.md)、および [ADR 一覧](./adr/README.md) で自律開発ルールと設計根拠を確認する
- **特定フェーズを実装・修正するとき**
  - 対応する `docs/design/*.md` と [言語仕様書](./spec/language-spec.md) を参照する
  - テスト追加の指針は [テスト戦略](./testing/strategy.md) を参照する
- **技術追加や依存クレート追加を検討するとき**
  - [技術選定](./architecture/tech-stack.md) の採用基準を確認し、大きな変更は ADR を起票する

## 詳細設計（`docs/design/`）

| ドキュメント | 主な担当クレート | 扱うテーマ |
| :--- | :--- | :--- |
| [frontend.md](./design/frontend.md) | `yuzu_syntax`, `yuzu_hir`, `yuzu_resolve` | 字句規則、Lossless CST、Pratt パーサ、曖昧構文先読み、HIR 脱糖、DAG モジュール解決 |
| [type-system.md](./design/type-system.md) | `yuzu_ty` | 型・行の内部表現、Rémy 行単一化、Lacks 制約、再帰型エイリアス、不透明型、演算子解決 |
| [effects-and-async.md](./design/effects-and-async.md) | `yuzu_ty`, `yuzu_analysis` | `Ask`/`Throw` の合成と消去、Maranget 網羅性検査・Row Narrowing、`Task` Must-Use 解析、`detach` 検査 |
| [comptime.md](./design/comptime.md) | `yuzu_comptime` | 決定論的 CTFE、燃料制（ステップ上限）、`comptime T: type` 特殊化、循環型展開、`std:json` 委譲 |
| [codegen-js.md](./design/codegen-js.md) | `yuzu_js` | JS AST、予約語衛生化、エフェクト呼び出し規約、パターン決定木変換、ランタイム補助、Source Map |
| [diagnostics-and-tooling.md](./design/diagnostics-and-tooling.md) | `yuzu_diagnostics`, `yuzu_driver`, `yuzu_cli` | エラーコード体系、`yuzu.json`、CLI サブコマンド、`std:*` 組み込み、将来の `fmt`/`lsp` |

## ドキュメント保守ルール

ドキュメントの陳腐化を防ぐため、以下を運用ルールとします。

1. **Single Source of Truth**:
   - 言語の意味論の正本は [`spec/language-spec.md`](./spec/language-spec.md) のみ。設計書に仕様全文を重複転記せず、該当セクションへのリンクで参照する。
2. **コードと同時更新（Same-PR ルール）**:
   - クレート構成・公開 IR・エラーコード・`yuzu.json` スキーマ・ABI を変更する PR では、該当する `docs/` を同一 PR 内で更新する。
3. **ADR は追記型（Immutable）**:
   - 一度採用された ADR の本文は書き換えず、方針を覆す場合は新しい ADR を作成し、旧 ADR のステータスを `Superseded by ADR-XXXX` に更新する。
4. **仕様の曖昧点を見つけたら推測で埋めない**:
   - 実装中の推測で暗黙仕様を増やさず、GitHub Issues に `type:decision` + `needs-human` として起票し、判断が確定した後に [`spec/language-spec.md`](./spec/language-spec.md) へ反映する。
5. **1 ドキュメント 1 責務**:
   - 設計書が肥大化（目安 400〜600 行超）した場合は、サブシステム単位またはトピック単位に分割し、`docs/README.md` の索引を更新する。
