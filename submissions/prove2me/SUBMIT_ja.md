# #250 Prove2Me 提出手順
対象: TCS500 #250 / TCS-6555 / TCS500.Atlas.TCS6555. https://prove2.me/theorems/4b267f4b-b28b-5d8a-8ffd-98df2d0236d4
#285 とは別の問題・フォルダです。既存の同じアカウント/APIキーを使えますが、APIキーをチャットやログに貼らないでください。
検証状況: The frozen original checkpoint records a successful 2,144-job integrated build and 1,211 axiom reports. A fresh modular rebuild with pinned dependency caches was stopped before completion (see partial log); the archived checkpoint build succeeded. The separately compiled immutable direct payload passed Lean type and axiom checking. Nanoda (0.4.33) accepted 22,380 exported declarations with no errors. con-ron independently accepted the same export in verified mode (exit 0; 21023 declarations). No remote Prove2Me acceptance, TCS500 recognition, comprehensive novelty review or completed human mathematical scrutiny is claimed.
1. GitHub Release の上のURLが実際に公開されていることを確認し、explanation.md のリンクを確認してください。
2. ZIP展開後、PowerShellで当該フォルダを開き、`python .\submit_prove2me.py`（ドライラン）。
3. `python .\submit_prove2me.py --check`。隠し入力でAPIキーを入力。TCS-6555、公式命題、Open、固定環境を確認。
4. 公式規約 https://prove2.me/terms を確認し公開に同意できる場合のみ `python .\submit_prove2me.py --submit`。最終確認は **PUBLISH TCS-6555**。#285の確認文字列ではありません。
5. 再送信せず `python .\submit_prove2me.py --poll` で判定。ACCEPTEDは形式検証の受理、TCS500認定とは別。
READY_FOR_SUBMISSION がない場合は提出を停止する設計です。サーバーの時間制限、大きなファイル等によるエラーの可能性は残ります。
