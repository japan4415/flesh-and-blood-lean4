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
