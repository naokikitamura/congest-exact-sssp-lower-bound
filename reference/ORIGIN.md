# 問題の識別と出典

- [TCS500 の問題ページ](https://vaclavrozhon.github.io/TCS500/#TCS-6555) と [Prove2Me 公式対応表](https://github.com/vaclavrozhon/TCS500/blob/codex/tcs500-lean/Atlas500/PROVE2ME.md)。依頼の番号は #250、識別子は TCS-6555。問題は Optimal exact single-source shortest paths in CONGEST。
- [Prove2Me 掲載ページ](https://prove2.me/theorems/4b267f4b-b28b-5d8a-8ffd-98df2d0236d4) の登録名は `TCS500.Atlas.TCS6555`。その中身は `AtlasA.TCS6555`。対象は後者の否定。
- [Václav Rozhoň による TCS500 原版](https://github.com/vaclavrozhon/TCS500/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Network.lean) から移した Prove2Me 版を使う。環境の詳細は [Lean の設定](https://github.com/prove2me/prove2me_workspace/blob/main/references/lean-setup.md) を参照。
- [Formalpedia の固定スナップショット](https://github.com/prove2me/formalpedia/tree/919d330fa98a790175cff0dde487f3b2602b875f/envs/0df444a) から公開定義と [問題の英文・型](https://github.com/prove2me/formalpedia/blob/919d330fa98a790175cff0dde487f3b2602b875f/envs/0df444a/Theorems/hex_4b/hex_26/Thm_TCS500_Atlas_TCS6555.lean) を取得した。問題ファイル原本全体の SHA-256 は `aa802abf1024cc08a309a7e88e7b8ea1417ea00f03d52464320707581297e921`。未証明のスタブは同梱せず、参照用にヘッダーを `statement.txt` に残した。Open 等の記載は取得した版での状態を示す。
- 依存順は [Foundations](https://prove2.me/theorems/59d04fc9-8a36-5937-a660-4117fc7edd1d) → [Automata](https://prove2.me/theorems/ec7fdfaa-8149-541f-bc54-133354cc6675) → [Network](https://prove2.me/theorems/2f551d7c-b9a2-52de-b220-b0d1290ceee0)。エクスポート用の `hex_XX.hex_YY.` が付いた import は通常のパスに戻し、各ファイル冒頭に変更点を注記した。Foundations では注記だけを追加した。最初の import 以降は UTF-8、LF、末尾改行 1 個で掲載本文と照合した。
- `hashes.json` に定義の由来、原本・同梱版・掲載本文の SHA-256 を記録している。`fixed.sha256` は固定資料の破損や版違いの検出用。公開データのライセンスは `LICENSE-Formalpedia.txt`、環境の書き出し記録は `MANIFEST.json` を参照。このライセンスは v7 の私稿や帰着メモには適用していない。

作業はローカルで行う。公開・投稿の処理は含まない。
