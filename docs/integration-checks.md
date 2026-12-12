# 統合後の検証と配信切り替え

`Integration checks` は公開 PR と main の更新で動きます。リポジトリの読み取り権限だけを指定し、チェックアウト時の認証情報を残しません。Cloudflare のアカウント情報、R2 の資格情報、運用モデル、過去の棋譜は渡しません。検証したイメージを本番に昇格させる処理はありません。

| 変更 | 検証 |
|---|---|
| ルール、カード、データ、ルートの Lake 設定、共通スクリプト、CI、未分類のパス | Engine、Kodachi、AI |
| `FabWasm.lean` | Engine、Kodachi |
| `web/`、`cloudflare/` | Kodachi |
| `FabBridge.lean`、`FabBridge/`、`ai/` | AI |
| `docs/`、ルートの README、NOTICE、LICENSE | 混入検査のみ |

複数箇所が変われば該当する検証をすべて行います。各サービス配下のロックファイルはそのサービスの対象です。

## 検証環境

- Kodachi は `cloudflare/` からビルドします。Web 資材と正規化したカードデータを参照します。対戦エンジンの更新時には Release Build とカード一覧の配信時期を合わせます。
- AI は Linux x86-64 上でルートから `./ai/scripts/build_bridge.sh` を実行します。CI が `.lake/build/bin/fab-env-server` を `ai/cloudflare/.bridge/` に配置し、`ai/cloudflare/` をビルドします。Docker のコンテキストは `ai/` で、送信対象を `ai/.dockerignore` で限定します。Cloudflare 上では Lean をコンパイルしません。
- 各ディレクトリで `npm ci`、`npm run typecheck`、`npm run build`、`npx cf deploy --prebuilt --dry-run` を実行します。AI のプレビュー設定には本番ドメインを設定していません。Worker のルーティングはモック、コンテナの対戦は外部通信なしで確認します。

## 混入検査

`python3 scripts/ci/test_check.py` でダミーの重み、棋譜、LFS、資格情報、削除済みのレイヤーの検査を再現できます。
`python3 scripts/ci/check.py --git origin/main HEAD` は途中で削除したファイルも含めて各コミットの Git オブジェクトを調べます。LFS はポインタの時点で拒否します。
`--image` には `docker save` の tar を渡します。配布ファイル、ディレクトリ、wheel、tar.gz は位置引数で渡します。

依存ライブラリに付属する検査用ファイルは `scripts/ci/runtime-fixtures.sha256` のパスとハッシュが一致した場合だけ許可します。変更時には配布元と内容を再確認してください。ファイル名、先頭バイト、既知のパターンによる検査では、任意のエンコードや未知の機密情報を網羅できません。公開前の許可リストとの照合も継続します。

## 本番切り替えと復旧

1. 現在のコミット、Worker とコンテナの版、トリガー、監視パス、バインディング、承認済みモデルの識別子を非公開で記録します。公開 CI から本番の配信権限を分離します。
2. AI の本番ビルドには検証済みネイティブバイナリを別途供給し、承認済みダイジェストとモデル互換性を照合します。プレビュー用のバインディングを本番に使用しないでください。対戦の保存先と Durable Object の継続性を確認します。
3. 明示承認後、旧トリガーを一時停止し、新しい配信元の main だけを有効にします。同じコミットで配信が重複しないこと、既存・新規セッション、棋譜一覧、1手進行、Kodachi の対戦を確認します。
4. 異常時は新しいトリガーを停止し、直前の正常な Worker、コンテナ、対応するモデル設定と旧トリガーを復元します。Kodachi は JS と WASM を同じ版に戻します。再検証までは旧環境と復旧用データを保持します。
