# Kodachi 向け AI API v1

[実行可能な契約](../contracts/ai-v1.ts) と [Kodachi の契約テスト](../kodachi/scripts/test-ai-contract.mjs) を同時に更新する。P2 の対象は通信仕様と参照ハンドラーまで。現在の Worker にはルートを登録していない。P3 で認証基盤、対戦・棋譜ストア、推論実装を接続する。既存の AI 練習 UI の Cookie はこの API の認証に使わない。

## 操作と認可

| メソッド | パス | 必要な権限 |
|---|---|---|
| POST | `/api/ai/v1/infer` | 当該対戦の手番席について AI に手を選ばせる権限 |
| POST | `/api/ai/v1/analyze` | 終局済み棋譜の指定局面と手番席の観測を解析する権限 |

HTTPS の `Authorization: Bearer <token>` を検証する。認証アダプターは署名、有効期限、発行元、対象サービスを検証して主体 ID を返す。トークンや R2 の資格情報をモデルに渡さない。主体ごとの共通枠は60秒に30回。両操作・全対戦を通じて共有し、認証後、本文の処理前に消費する。実環境では共有ストアで原子的に消費し、障害時は処理を中止する。

ストアは検証済みの主体と操作を基に利用許可を確認し、許可された席のスナップショットだけを返す。閲覧、解析、学習への利用は別の権限とする。推論中の局面変更や権限失効を検出するため返却前にも最新状態を取得する。管理、学習、モデル差し替え、重み取得の操作は提供しない。

## リクエスト

`Content-Type: application/json`、UTF-8 で最大 8192 バイト。次は解析の例で、推論では `played` を省く。

```json
{
  "game": "example-game",
  "position": "branch2-p7",
  "engine": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "seat": 1,
  "actions": [0, 1],
  "played": 0
}
```

- `game` は対戦または棋譜、`position` はその中で再利用しない局面 ID。どちらも英数字、ハイフン、下線の1〜80文字。分岐や巻き戻しでも異なる ID を割り当てる。
- `engine` は [棋譜 v2](replay-contract.md) と同じ Linux 実行ファイルの SHA-256 全64桁。WASM と Linux の対応は配布時の version.json で確認する。
- `seat` は Lean の手番席 0 または 1。ブラウザの1始まりの席は変換する。対戦中の他方の席や観戦者は要求できない。
- `actions` はその局面で Lean が発行した合法手の idx を順番どおりに指定する。重複なしの非負安全整数1〜256件。手の識別には局面 ID と idx を併用する。解析の `played` は棋譜に記録した実際の idx と一致させる。
- 追加キー、クエリ指定、クライアントが用意した盤面やモデル指定を拒否する。推論入力はストア側で再現した Lean の手番視点から組み立てる。

### 推論への入力

`include_view=true`、`include_oracle=false` の FabBridge 出力から `actorInput` が対戦・局面・エンジン・席、ターン、フェーズ、ライフ、可視ゾーン、合法手の idx・種類・対象・数値を抽出する。相手の手札とアーセナル、双方の山札は枚数のみ。裏向きカードの ID、訓練用 oracle、全イベント、乱数、終局結果、実際に選ばれた手は渡さない。候補の生成で相手の完全情報を参照しない。対戦 ID と局面 ID は応答の照合に使うメタデータで、学習特徴量には含めない。推論先は受領した両 ID を応答に含める。

## 成功応答

```json
{
  "game": "example-game",
  "position": "branch2-p7",
  "engine": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "perspective": 1,
  "model": "example-v1",
  "candidates": [{"action": 1, "value": 0.3}]
}
```

`perspective` は評価対象の手番席。候補は推奨順で1〜5件、合法手から重複なく選ぶ。値はその席にとって敗北 −1、引き分け 0、勝利 +1 とした期待値。モデル名は検証済み配布版の公開識別子のみ。応答は許可した項目だけで再構成する。クライアントは受信時に `readAdvice` で現在の局面・合法手と照合し、手の確定前にも Lean で検証する。API 呼び出し自体は対戦を進めない。

## エラー

本文は `{"error":"stale_position"}` のような固定コードのみ。全応答に `Cache-Control: no-store` を付ける。

| HTTP | コード |
|---|---|
| 400 / 413 / 415 | invalid_request / too_large / unsupported_media_type |
| 401 / 403 | unauthorized / forbidden |
| 404 / 405 | not_found / method_not_allowed |
| 409 | engine_mismatch または stale_position。版と局面を再取得する |
| 422 | invalid_action。合法手または棋譜と不一致 |
| 429 | rate_limited |
| 502 | invalid_prediction。候補、評価視点、モデル版が不正 |
| 503 / 504 | unavailable / timeout。既定の期限は全体で5秒。遅れて届いた応答を破棄する |

サービス障害時も対人戦や棋譜の再生は独立して動かす。テストはリポジトリ直下で Node.js 24 の `node --test kodachi/scripts/test-ai-contract.mjs` を実行する。
