# Yuzu ドキュメント索引

本ディレクトリは、Yuzu 言語およびコンパイラ実装の公式ドキュメントを管理します。  
すべてのドキュメントは **「現在のコードベースと言語仕様の真実のみ」** を記述し、1 テーマ 1 正本で保守します（規約詳細：[`contributing/standards.md`](./contributing/standards.md)）。

## ディレクトリ構成

```text
docs/
├── README.md                        # 本ファイル（全体索引・保守ルール）
├── spec/
│   └── language-spec.md             # 言語仕様の正本（Tier 3）
├── architecture/
│   ├── overview.md                  # コンパイラ全体像・IR 階層・技術選定と設計根拠
│   └── directory-structure.md       # ワークスペース・クレート依存 DAG・ディレクトリ構造
├── design/                          # サブシステム別の詳細設計と設計根拠
│   ├── frontend.md                  # Lexer / Parser (CST) / HIR / 名前解決
│   ├── type-system.md               # 型表現・行多相単一化・不透明型・再帰型
│   ├── effects-and-async.md         # Ask / Throw・非同期・網羅性検査
│   ├── comptime.md                  # CTFE・型リフレクション・特殊化・std:json
│   ├── codegen-js.md                # JS AST・ESM 生成・エフェクト ABI・ランタイム
│   └── diagnostics-and-tooling.md   # 診断・CLI・yuzu.json・標準ライブラリ
└── contributing/                    # 開発運用・品質規約・テスト戦略
    ├── workflow.md                  # Git / PR / 自律レベル / GitHub Issues 運用
    ├── standards.md                 # 機械的ガードレール・ドキュメント＆コメント規約
    └── testing.md                   # 多層テスト戦略・仕様トレーサビリティ・CI ゲート
```

## 目的別の読み方

- **プロジェクトの全体像を把握するとき**: [`language-spec.md`](./spec/language-spec.md) → [`overview.md`](./architecture/overview.md) → [`directory-structure.md`](./architecture/directory-structure.md)
- **開発ルール・規約を確認するとき**: [`AGENTS.md`](../AGENTS.md) → [`workflow.md`](./contributing/workflow.md) / [`standards.md`](./contributing/standards.md)
- **特定フェーズを実装・修正するとき**: 対応する `docs/design/*.md` と [`testing.md`](./contributing/testing.md)

## 詳細設計（`docs/design/`）

| ドキュメント | 主な担当クレート | 扱うテーマ |
| :--- | :--- | :--- |
| [frontend.md](./design/frontend.md) | `yuzu_syntax`, `yuzu_hir`, `yuzu_resolve` | 字句規則、Lossless CST、Pratt パーサ、先読み、HIR 脱糖、DAG モジュール解決 |
| [type-system.md](./design/type-system.md) | `yuzu_ty` | 型・行の内部表現、Rémy 行単一化、Lacks 制約、再帰型エイリアス、不透明型、演算子解決 |
| [effects-and-async.md](./design/effects-and-async.md) | `yuzu_ty`, `yuzu_analysis` | `Ask`/`Throw` の合成と消去、Maranget 網羅性検査・Row Narrowing、非同期規則 |
| [comptime.md](./design/comptime.md) | `yuzu_comptime`, `yuzu_ty` | 決定論的 CTFE、燃料制、`comptime T: type` 特殊化、循環型展開、`std:json` 展開 |
| [codegen-js.md](./design/codegen-js.md) | `yuzu_js` | JS AST、予約語衛生化、エフェクト ABI、パターン決定木変換、ランタイム補助 |
| [diagnostics-and-tooling.md](./design/diagnostics-and-tooling.md) | `yuzu_diagnostics`, `yuzu_driver`, `yuzu_cli` | エラーコード体系、`yuzu.json`、CLI サブコマンド、`std:*` 組み込み |

## 保守ルール

1. **Single Source of Truth**: 言語意味論の正本は [`spec/language-spec.md`](./spec/language-spec.md) のみ。設計書に仕様全文を重複転記せずリンクで参照する。
2. **Same-PR 更新**: クレート構成・公開 IR・エラーコード・`yuzu.json`・ABI を変更する PR では、該当する `docs/` を同一 PR 内で更新する。
3. **現在状態のみ（Current-State-Only）**: 過去の経緯・廃止機能との対比・開発プロセス参照・未実装機能の実装済み記述を書かない。動的タスクは GitHub Issues に一本化する。
4. **仕様の曖昧点は推測しない**: 仕様判断が必要な論点は GitHub Issues に `type:decision` + `needs-human` として起票し、合意後に [`spec/language-spec.md`](./spec/language-spec.md) へ反映する。
