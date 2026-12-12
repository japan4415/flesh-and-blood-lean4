# Kodachi

`web/` に画面と WASM 用 C コード、`cloudflare/` に配信と WebRTC の接続を仲介する Worker、`scripts/` にローカルサーバーとテストがあります。対戦の進行はホスト側の WASM が担当します。人間同士の対戦に AI の起動やモデルは不要です。

## 単独ビルド

リポジトリ直下から Node.js 24 で実行します。ビルドには共通の `data/normalized/` が必要です。Lean のビルドは行いません。

```sh
node kodachi/scripts/test-fabrary.mjs
cd kodachi/cloudflare
npm ci
npm run typecheck
npm run build
node ../scripts/test-output.mjs
npx cf deploy --prebuilt --dry-run
python3 ../../scripts/ci/check.py .cloudflare/output
```

ローカル対戦では、同じ版の `fab.js` と `fab.wasm` をリポジトリ直下の `.lake/wasm/output/` に配置し、直下から `node kodachi/scripts/serve-wasm.mjs` を実行します。自分で生成する場合は [WASM のビルド手順](../README.md#webassembly) を参照してください。ローカルでは HTTP で接続情報を交換し、公開版では WebSocket と SignalingRoom を使います。

## Workers Builds と切り戻し

1. 移行 PR をマージする直前に、Kodachi の main 用トリガーの設定を保存し、[workers-builds.json](workers-builds.json) の2項目を反映します。このファイルは設定変更用の差分です。Cloudflare は自動で読み込みません。既存の `npm run build`、`npx cf deploy --prebuilt`、main の指定、シークレットは維持します。マージが中止されたらすぐ保存した設定に戻します。
2. main の対象パスの変更で Kodachi のみを配信します。AI の配信と R2 の WASM 更新は別管理です。C コードを変更した場合は別途 Release Build で生成した JS と WASM の組を確認します。
3. `https://kodachi.discord.jp` のトップ、`/silver-age`、`/classic-constructed`、`/wasm/fab.js`、`/wasm/fab.wasm` とクロスオリジン分離を確認します。公開版の `/draft` は準備中、ローカルはプレイ可能です。両形式でゲストの招待、デッキ登録、先攻選択、ゲスト側のページ再読み込みと同じ席への復帰を確認します。
4. 障害時は Workers の Deployments から Kodachi の直前の正常なバージョンへ戻し、同じ確認を行います。配置変更自体も取り消す場合は旧ルート `/cloudflare`、監視対象 `cloudflare/*`、`web/*` と同じ3つの JSON に戻してから移行コミットを revert します。Worker のロールバックでは R2 は戻りません。WASM も変更した場合だけ、検証済みの旧版2ファイルを対で復元します。

## AI 練習対戦

Silver Age のルーム画面で「AI 練習対戦」を選び、Bravo の Guardian 練習デッキで対戦します。両席で公開サンプル `ai/decks/silver_age/sample.json` を使い、装備と山札は自動選択します。人間は席 0、AI は席 1 です。既存の招待 URL、Classic Constructed とドラフトは対象外です。

- 対人戦と同じ `createDuelBoard` を使います。AI 戦は AI コンテナ内の Linux 版 Lean で進行します。ブラウザには人間の観測と合法手を返し、AI の選択には手番の観測だけを使います。訓練用 oracle は取得しません。
- `POST /api/practice` は同一オリジン、HttpOnly Cookie、対戦 ID、IP ごとの利用上限（60秒に30リクエスト）で制限します。AI Worker の専用エントリーポイントはサービスバインディングから呼びます。公開の解析 API や学習操作は開放しません。AI の判断と適用は同じロック内で行うため、ブラウザに候補手を中継させません。
- 手は対戦 ID、局面の通し番号、合法手番号で照合します。通信失敗時は同じ手を再送せず、再接続で最新状態を読みます。同じタブでの再読み込みに対応します。コンテナの停止やモデル更新で対戦が失効した場合は新規開始が必要です。
- 終局時は非公開の棋譜用 R2 の `practice/` 配下に v2 棋譜を上書き禁止で保存します。保存確認後にだけ完了を表示します。途中の対戦の永続化は対象外です。

### 段階的な有効化

1. AI Worker を先に配信し、`KodachiPractice` の名前付きエクスポートと既存の配信用モデル設定を確認します。既存のモデルとエンジンの組を維持します。Workers Builds 成功後、Containers の対象ロールアウトが完了し、アプリの稼働イメージが配信ログのダイジェストと一致するまで待ちます。旧コンテナは新規の内部パスに 404 を返すことがあります。
2. Kodachi の Workers Builds でビルド変数 `KODACHI_AI_WORKER` に同一アカウントの対象 AI Worker 名を設定して再ビルドします。モデルやストレージの資格情報は渡しません。未設定時は AI 導線とバインディングを作りません。配信後は練習対戦の開始と最初の一手まで確認します。停止時は変数を外して Kodachi を再配信してから AI 側を戻します。
3. CI は `ai-preview` で型とバインディングを検証します。ローカルで同じ検証をする場合は単独ビルド前に `export KODACHI_AI_WORKER=ai-preview` を設定します。実際の接続先が必要な配信は行いません。
4. `cd ai` の後に `OMP_NUM_THREADS=1 uv run --no-sync pytest -q tests/test_release.py -k kodachi` で合成モデルと Lean による終局・棋譜再生テストを実行できます。Worker のテストで R2 の書き込み失敗と非公開データの除外を確認します。

### 自分の棋譜と AI 解析

- 新規発行の Cookie は 30 日間有効です。所有者は同じ Cookie を持つブラウザです。Cookie を失うと再取得できません。Cookie の失効は R2 のデータ削除を意味しません。
- 同じ API の `list` で 25 件ずつ一覧を取得し、`replay` で保存済みの自分の手番と終局盤面を読みます。手番間の AI 操作はまとめて進みます。旧形式は再生用の盤面がないため一覧から選ぶと理由を表示します。
- 人間の着手時にその席の観測から局面評価と合法手の方策確率を計算し、終局後にだけ閲覧できます。候補の割合は勝率を表しません。モデル版・重み・エンジンが変わった場合は盤面と実際の手だけを表示します。再生には Worker と非公開 R2 が必要です。推論コンテナは起動しません。
- 非公開オブジェクトには元の v2 棋譜と閲覧用の盤面を一緒に保存します。ブラウザにはシードや完全な手順を返しません。学習への同意は扱わず、練習棋譜はすべて学習対象外です。学習サンプル生成時にも `private_review` または旧形式を含む練習用 UUID の棋譜を拒否します。
