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

### AI の配信用ビルド

配信前の検証には通常の `npm run build` を使います。配信用の `npm run build:ci` は、保護された main 専用のビルド環境で `ai/cloudflare/` から実行します。公開 PR やプレビューには次の変数を渡しません。

| ビルド変数 | 内容 |
|---|---|
| `FAB_DEPLOY_TARGET` | 既存の `worker`、`container`、棋譜用 R2 の `bucket`、`domain`、整数の `maxInstances` を指定する JSON |
| `FAB_BRIDGE_PIN` | 承認済みの Lean 入力の `source` と展開後の実行ファイルの `sha256` を指定する JSON |
| `FAB_BRIDGE_READER` | バイナリ専用 R2 の読み取りに限定したシークレット。JSON のキーは `account`、`bucket`、`access_key`、`secret_key`、必要なら `session_token` |

1. 信頼できる Linux x86-64 環境のクリーンなチェックアウトで `./ai/scripts/build_bridge.sh` を実行します。モデル互換性の確認後、次のコマンドで両方のハッシュを記録します。Lean の入力ディレクトリや外部データを追加した場合は `sourceDigest` の対象も見直します。

   ```sh
   sha256sum .lake/build/bin/fab-env-server
   cd ai/cloudflare
   npm ci
   node --input-type=module -e 'import {sourceDigest} from "./scripts/build-ci.mjs"; console.log(await sourceDigest())'
   ```

2. バイナリを gzip 圧縮し、専用 R2 の `linux-amd64/<sha256>.gz` に上書き禁止で登録します。書き込み資格情報はビルド環境に渡しません。モデル用のシークレットも Worker の実行時に限定します。
3. `npm run build:ci` が成功した場合だけ、同じジョブで `npx cf deploy --prebuilt --dry-run` を実行し、既存のリソースと照合します。`FAB_VERIFIED_TARGET` は子プロセス用の内部変数なので環境に設定しません。入力の変更や照合失敗時は古いビルド結果を配信せず、再検証します。
4. このビルドは公開用の練習デッキを使います。本番デッキ、モデル、棋譜の互換性を確認し、上記の切り替え手順に従ってから配信します。

### AI の実行時デッキと既存棋譜

配信時は Worker のシークレット `FAB_SERVING_DECK` に、正規化済みの Silver Age デッキを JSON で設定します。公開 PR、ビルド環境、Docker イメージには運用デッキを渡しません。対戦画面にはデッキ名やヒーロー、対戦に必要なカード情報が表示されます。デッキの内容をプレイヤーから秘匿する仕組みではありません。

- `deck_id` は英数字・ハイフン・アンダースコアの1〜120文字で、既存棋譜の `decks/silver_age/<deck_id>.json` と一致させます。論理名として比較し、ファイルは読み込みません。既存の ID で異なる構成を配信すると再生結果が変わり得ます。
- 起動時に設定が欠けている場合や検証に失敗した場合は、練習デッキに切り替えず停止します。モデル、エンジン、デッキの組み合わせを非公開環境で確認してください。
- デッキの JSON 文字列を変更すると進行中の対戦は新しいセッションになります。棋譜一覧は従来と同じ Cookie を使います。切り替え前のテスト棋譜で再生と次の1手を確認します。
