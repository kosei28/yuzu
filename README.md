# Yuzu

Yuzu（拡張子 `.yuzu`）は、ECMAScript Modules（`.mjs`）へ直接コンパイルされる静的型付けプログラミング言語です。  
小さな直交する言語コア（行多相・多相バリアント・不透明型・透過エフェクト・`async`/`Task`・`comptime`）から、完全な型健全性と実用的な JavaScript 親和性を両立させることを目指しています。

コンパイラおよびツールチェーンは **Rust** で実装し、短期的な実装速度よりも**長期的な保守性・健全性の検証容易性・IDE/ツール拡張性**を最優先に設計しています。

## 設計原則

1. **完全な型健全性（Soundness）**: 暗黙の型変換・暗黙の `null`/`undefined`・未追跡例外・未処理の Promise 拒否を静的に排除する。
2. **単一化ベースの明示的型推論**: 暗黙の部分型付けを持たず、パラメトリック多相と行多相（レコード・バリアント・エフェクト）の単一化で型を決定する。
3. **モジュール境界による明確な責務分離**: コンパイラ内部も言語自体も「小さく直交する部品の合成」として構成し、各フェーズの契約（不変条件）を型とテストで固定する。
4. **ゼロコスト消去と人間可読な ESM 出力**: 型情報や不透明型を完全消去し、大規模ランタイムなしで動作する 1 ファイル 1 モジュールの `.mjs` を生成する。

## ドキュメント

すべての仕様・アーキテクチャ・設計・テスト戦略・意思決定記録は [`docs/`](./docs/README.md) に整理されています。

| カテゴリ | エントリーポイント | 内容 |
| :--- | :--- | :--- |
| **全体索引** | [`docs/README.md`](./docs/README.md) | ドキュメント構成、読み順、保守・更新ルール |
| **言語仕様** | [`docs/spec/language-spec.md`](./docs/spec/language-spec.md) | Yuzu 言語仕様書（正本） |
| **アーキテクチャ** | [`docs/architecture/overview.md`](./docs/architecture/overview.md) | パイプライン、IR 階層、モジュール分割、クエリ駆動設計 |
| **技術選定** | [`docs/architecture/tech-stack.md`](./docs/architecture/tech-stack.md) | Rust クレート・ツールチェーンの選定理由と比較検討 |
| **ディレクトリ構造** | [`docs/architecture/directory-structure.md`](./docs/architecture/directory-structure.md) | Cargo ワークスペース、クレート依存規則、リポジトリ構成 |
| **詳細設計** | [`docs/design/`](./docs/README.md#詳細設計docsdesign) | フロントエンド、型システム、エフェクト、Comptime、JS 生成、診断/CLI |
| **テスト戦略** | [`docs/testing/strategy.md`](./docs/testing/strategy.md) | 単体・Snapshot・UI・Property・Node.js E2E 検証と CI 方針 |
| **AI エージェント規約** | [`AGENTS.md`](./AGENTS.md) | AI 駆動開発の行動契約・禁止事項・必須検証コマンド・参照マップ |
| **開発・Git・タスク管理** | [`git-workflow.md`](./docs/contributing/git-workflow.md) / [`task-management.md`](./docs/contributing/task-management.md) / [`ai-guardrails.md`](./docs/contributing/ai-guardrails.md) | Conventional Commits、GitHub Issues 自律タスク管理、3 段階自律レベル、Auto-Merge、機械的ガードレール（入口：[`CONTRIBUTING.md`](./CONTRIBUTING.md)） |
| **意思決定記録 (ADR)** | [`docs/adr/README.md`](./docs/adr/README.md) | 不可逆性の高い設計判断とその根拠 |

## ライセンス

本プロジェクトは、以下のいずれかのライセンスの下でデュアルライセンスされています：

- [MIT License](./LICENSE-MIT)
- [Apache License, Version 2.0](./LICENSE-APACHE)

利用者およびコントリビュータは、目的に応じてどちらか一方のライセンスを選択できます。
