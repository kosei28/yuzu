## Summary
<!-- 1〜3 行で Why / What を簡潔に記述 -->

## Metadata
- **Autonomy-Tier**: Tier 1 | Tier 2 | Tier 3
- **Spec / Issue**: <!-- 例: docs/spec/language-spec.md §3.2, Closes #1 -->
- **Breaking Change**: No | Yes

## Changes
- 

## Verification
- [ ] `cargo fmt --all -- --check`
- [ ] `cargo clippy --workspace --all-targets -- -D warnings`
- [ ] `cargo deny check`
- [ ] `cargo xtask arch-check`
- [ ] `cargo test --workspace`

## Guardrail Self-Check
- [ ] 既存テストの削除・弱体化・`#[ignore]` 追加をしていない
- [ ] 新規 `#[allow(...)]` や `unsafe` を正当な理由なく追加していない
- [ ] 仕様・IR・エラーコード変更に伴い関連 `docs/` を同一 PR で更新した
- [ ] ドキュメント・コメント・テスト名は最新状態のみを記述し、自明な What コメントや歴史的・プロセス参照を含まない
