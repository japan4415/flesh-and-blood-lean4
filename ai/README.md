# FaB AI

Lean の対戦エンジンを使う Python の学習・探索・推論環境です。自作の練習用デッキで対戦できます。
コードの著者は japan4415、ライセンスは Apache-2.0 です。第三者の権利については [NOTICE](../NOTICE) を参照してください。

## 開発とテスト

Linux、Git、[elan](https://lean-lang.org/install/)、[uv](https://docs.astral.sh/uv/) が必要です。
リポジトリ直下から次の順に実行します。初回は Python 3.12 以上、PyTorch、Lean の依存関係を取得します。

```sh
cd ai
uv sync --locked --all-extras
./scripts/build_bridge.sh
uv run --no-sync ruff check .
OMP_NUM_THREADS=1 uv run --no-sync pytest -q -ra
uv run --no-sync fab-ui
```

ブラウザで http://127.0.0.1:8765 を開き、対戦を開始します。ローカル UI には学習やファイル操作の機能があるため、外部へ公開しないでください。
カード画像の取得には外部への通信が発生します。基本テストには保存済みの重み、実棋譜、R2 の資格情報は不要です。

- ルートの Lake パッケージで `FabBridge/` と `fab-env-server` をビルドします。ブラウザと同じ `FabDriver/Constructed.lean` が両形式のカードDB、禁止・制限、登録判定を提供します。
- モデルの互換性確認には `.lake/build/bin/fab-env-server` の SHA-256 の先頭40桁を使います。`cd ai` 後に `uv run --no-sync python -c 'from fab_ai.model.release import engine_revision; print(engine_revision())'` で確認できます。学習時の値を記録し、配布時の `--training-engine` に渡してください。異なるバイナリや旧Gitリビジョンを指定したモデルは再検証が必要です。
- `scripts/build_bridge.sh` はネイティブサーバーと Silver Age のカードカタログを生成します。エンジン更新後は再実行してください。
- `uv run --no-sync python scripts/train.py --help` と `uv run --no-sync python scripts/eval.py --help` で学習と評価の引数を確認できます。
- 生成物、重み、棋譜、取得したデッキ、秘密情報はコミットしないでください。読み込む重みは信頼できるものに限定してください。

### 既存の推論モデルを新しいエンジンで再検証する

信頼できる非公開の Linux 環境で `scripts/build_bridge.sh` を実行し、配信予定のバイナリと SHA-256 を照合します。承認済みの旧版マニフェストを `FAB_MODEL_RELEASE`、配布用 R2 の読み取り専用設定を `FAB_MODEL_READER` に渡します。対象は配布済みの推論モデルに限定します。

```sh
uv run --no-sync python scripts/revalidate_release.py \
  --version "$NEW_VERSION" --target-engine "$APPROVED_ENGINE"
```

`APPROVED_ENGINE` は配信予定の SHA-256 の先頭40桁です。旧版と異なるバージョン名を指定します。旧版のハッシュとメタデータ、再保存後の設定と重みの一致、練習デッキでの推論と3手の進行を確認し、候補の SHA-256 だけを出力します。元のマニフェストは候補内の `source_release` に保存します。対戦強度や別デッキの互換性は別途検証してください。

候補の承認後に限り、同じ環境で配布用 R2 の書き込み設定を `FAB_MODEL_WRITER` に渡し、上記のコマンドに `--publish-sha256 "$APPROVED_SHA256"` を追加します。再生成した候補が承認値と一致した場合に限り、同一バケットに上書き禁止で登録します。通常の読み込み処理で再取得と検証に成功すると新しいマニフェストが出力されます。書き込み後の検証が失敗した場合は登録済みオブジェクトを確認し、配信を保留します。Worker の設定は自動更新されません。マニフェストや出力は非公開で保管してください。

棋譜の版、再生時の照合、旧版の扱いは[エンジン API と棋譜の互換性](../docs/replay-contract.md)を参照してください。

### Bravo の対面別モデル

Kodachi の AI 練習対戦では席 1 が運用デッキの Bravo、席 0 がプレイヤーです。デッキを持ち込まない場合は両席が同じ運用デッキを使います。相手のヒーローごとに、承認済みのミラー用モデルから独立して追加学習します。訓練用に用意した Silver Age デッキの正規化済み JSON を使います。ユーザーの棋譜やデッキを収集して学習する処理はありません。

配信と同じ Linux バイナリを用意し、非公開の学習環境で配信と同じ Bravo の正規化済み JSON を `FAB_SERVING_DECK` に設定します。ミラー単体のマニフェストを `FAB_MODEL_RELEASE`、非公開 R2 の読み取り専用設定を `FAB_MODEL_READER` に指定します。`ai/` で実行してください。

```sh
OMP_NUM_THREADS=1 uv run --no-sync python scripts/train_matchup.py "$OPPONENT_JSON" \
  --games 16 --iterations 4 --out "$PRIVATE_CHECKPOINT"
```

1 回の更新ごとに指定試合数を実行し、席 0 のヒューリスティック方策に対して Bravo の手だけを PPO で学習します。出力にはBravo の登録内容・装備・山札の SHA-256、対面ヒーロー ID、元のリリース、エンジン、試合数が含まれます。評価用には別のデッキやシードを使い、学習中の勝敗を強さの評価に使わないでください。

検証と承認を経た候補は `python -m fab_ai.model.release` で非公開 R2 に登録します。Worker の `FAB_MODEL_RELEASE` には既存のミラー用マニフェストに任意の `matchups` フィールドを追加します。値はヒーローの CardId をキー、同じエンジンに対応した配信用マニフェストを値とする JSON オブジェクトです。個々のモデルの再検証には各マニフェストを単独で渡します。

Lean がデッキを受理した後、対象のモデルだけを追加取得します。同じ Bravo と、対面別モデルが未登録のヒーローにはミラー用モデルを使います。登録したモデルの取得・ハッシュ・ヒーロー・運用デッキ照合に失敗した場合は開始を停止します。設定変更はコンテナと棋譜解析の互換性判定に影響します。切り戻しは直前のマニフェスト全体を復元してください。

運用デッキ変更時は旧対面モデルを外し、ミラー単体で切り替えてから新しいデッキで再学習した対面モデルを登録します。旧デッキの棋譜は盤面を閲覧できますが、現在のデッキでの解析と分岐は無効になります。
