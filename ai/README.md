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
