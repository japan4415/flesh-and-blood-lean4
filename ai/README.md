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

### Bravo ミラーの固定シード評価

M3.5、v5、v6 と、第141〜340戦で使用した固定戦略の総当たりです。学習・配信は実行しません。配布用の Linux エンジン、そのエンジンが出力したカタログ、同一の運用デッキと信頼できる重みを使います。各 SHA-256 は保存時の記録と照合してください。

```sh
uv run --no-sync python scripts/bench_bravo.py \
  --deck "$BRAVO_DECK" --catalog artifacts/cards_silver_age.json \
  --m35 "$M35_PATH" "$M35_SHA256" --v5 "$V5_PATH" "$V5_SHA256" \
  --v6 "$V6_PATH" "$V6_SHA256" --output "$PRIVATE_DIR/paired" \
  --seed 3100000000 --pairs 500 --workers 4
uv run --no-sync python -m fab_ai.eval.bravo_report "$PRIVATE_DIR/paired"
```

評価専用のシード 3100000000〜3100000499 は学習や手の調整に使いません。各シードで全6通りの対戦を行い、同じ初期局面で担当する席を入れ替えます。各組1,000試合、計6,000試合です。モデルは練習対戦と同じ支払い確認を通した最確手を選びます。

- 出力先は非公開の専用ディレクトリにし、同時に複数の実行から書き込まないでください。中断後に同じコマンドを実行すると、入力と設定を照合し、未完のペアから再開します。
- 集計時に `--partial` を付けると、6通りすべてが揃ったシードのみを表示します。途中経過で採用を決めず、完走後に判断してください。
- `matches` は左側から見た勝敗、先後別の勝ち数、2勝・2敗の組数、平均ライフ差、平均ターン数、巻き戻し回数です。引き分けは勝ちに含めません。打ち切りを含む比較では勝率を出しません。
- `against_fixed` は同じシード・先後で固定戦略と戦ったときの勝率差（左から右を引く）と、右から左に変えたときに勝敗が逆転した件数です。
- 95%区間は各シードの2試合の平均、またはそのモデル間差を単位に、復元抽出を1万回繰り返した分布の2.5・97.5パーセンタイルです。30組未満または全組同値の場合、区間は未算出です。主比較は v6 対 v5 とし、他の比較は補足に使います。

### 初期重みを変えた模倣学習の比較

`finetune` は M3.5 の重みを読み込み、`scratch` は M3.5 と同じ構造のネットワークをランダムに初期化します。両者とも固定戦略が複数の合法手から選んだ手を交差エントロピーで学習します。勝敗にかかわらず採用し、強制手と対戦相手の手を除きます。方策に関わる層全体が更新対象で、価値推定の正しさは評価しません。

入力は非公開の JSONL で、1行につき `trace` に `ReplayTrace`、`seat` に固定戦略の席番号（0 または 1）を入れます。対戦ごとに別のシードを使用してください。再生時にエンジンとデッキの識別情報、各局面と選択、固定戦略の判断、終局を検証します。訓練用と検証用を試合単位で分けます。

```bash
set -e
umask 077
export OMP_NUM_THREADS=1
catalog=artifacts/cards_silver_age.json
for split in train test; do
  uv run --no-sync python scripts/bravo_demonstrations.py --deck "$BRAVO_DECK" \
    --catalog "$catalog" --records "$PRIVATE_DIR/$split.jsonl" --output "$PRIVATE_DIR/$split.pt"
done
for arm in finetune scratch; do
  uv run --no-sync python -m fab_ai.train.bravo_imitation --mode "$arm" \
    --dataset "$PRIVATE_DIR/train.pt" --catalog "$catalog" --base "$M35_PATH" \
    --base-sha256 "$M35_SHA256" --output "$PRIVATE_DIR/$arm.pt" >"$PRIVATE_DIR/$arm.log" &
  pids+=("$!")
done
for pid in "${pids[@]}"; do wait "$pid"; done
for arm in finetune scratch; do
  uv run --no-sync python -m fab_ai.eval.bravo_agreement --catalog "$catalog" \
    --dataset "$PRIVATE_DIR/test.pt" --model "$PRIVATE_DIR/$arm.pt" "$(tail -1 "$PRIVATE_DIR/$arm.log")"
done
uv run --no-sync python scripts/bench_bravo.py --imitation --deck "$BRAVO_DECK" \
  --catalog "$catalog" --m35 "$M35_PATH" "$M35_SHA256" \
  --finetune "$PRIVATE_DIR/finetune.pt" "$(tail -1 "$PRIVATE_DIR/finetune.log")" \
  --scratch "$PRIVATE_DIR/scratch.pt" "$(tail -1 "$PRIVATE_DIR/scratch.log")" \
  --output "$PRIVATE_DIR/comparison" --seed 3100001000 --pairs 30 --workers 4
uv run --no-sync python -m fab_ai.eval.bravo_report "$PRIVATE_DIR/comparison"
```

乱数シード731、バッチサイズ128、AdamW の学習率0.0002、8エポックで揃えます。検証用の一致率は支払い確認前の方策を評価します。実戦では同じ支払い確認を適用します。主比較は両モデルの直接対戦で、対 M3.5 と対固定戦略も確認します。初回の30シードは探索的な比較に使い、本番採用の判断には新しいシードでの追試が必要です。

直接対戦だけを再評価するときは、上記の対戦コマンドで `--imitation` に `--head-to-head` を追加し、出力先を別のディレクトリにします。M3.5 の重みは追加学習の出発点を照合するために指定します。例えば `--seed 3100002000 --pairs 500` で、前回と重ならない500シード、計1,000試合を実行できます。集計時は同じ出力先を指定します。固定戦略との比較を含まないため、`against_fixed` は空になります。

### v7 と固定戦略の比較

`--compare-fixed` は同じモデルに対して、元の教師 `BravoFixed` と改良版 `BravoSparring` を同じ山順・先後で試します。モデルには非公開の学習済みチェックポイントを使います。従来の模倣学習用の棋譜再生と総当たりでは引き続き元の教師を使います。

```sh
uv run --no-sync python scripts/bench_bravo.py --compare-fixed \
  --deck "$BRAVO_DECK" --catalog artifacts/cards_silver_age.json \
  --finetune "$V7_PATH" "$V7_SHA256" --output "$PRIVATE_DIR/sparring" \
  --seed 3100004010 --pairs 20 --workers 4
uv run --no-sync python -m fab_ai.eval.bravo_report "$PRIVATE_DIR/sparring"
```

1シードあたり旧版と改良版がそれぞれ先攻と後攻を務め、計4試合です。`fixed-finetune` と `sparring-finetune` はそれぞれの固定戦略から見た成績です。`sparring_vs_fixed` は同じモデルに対する改良版と旧版の勝率差および勝敗の変化を示します。今回のシードは再現用です。新たな調整の評価には別のシードを指定してください。

### 改良した固定戦略を教師に追加学習する

`--teacher sparring` を指定すると、棋譜を再生して BravoSparring の判断と一致することを確認します。省略時は従来の BravoFixed です。v8 候補では運用デッキのミラーで BravoSparring と v7 を対戦させ、3100005000 から連続100シードを使いました。偶数シードは教師が先攻、奇数は後攻です。上限終了は訓練用 JSONL から除きます。

```bash
set -eu
umask 077
export OMP_NUM_THREADS=1
catalog=artifacts/cards_silver_age.json
uv run --no-sync python scripts/bravo_demonstrations.py --teacher sparring \
  --deck "$BRAVO_DECK" --catalog "$catalog" --records "$PRIVATE_DIR/sparring.jsonl" \
  --output "$PRIVATE_DIR/sparring.pt"
uv run --no-sync python -m fab_ai.train.bravo_imitation --mode finetune \
  --base "$V7_PATH" --base-sha256 "$V7_SHA256" --catalog "$catalog" \
  --dataset "$PRIVATE_DIR/sparring.pt" --output "$PRIVATE_DIR/v8.pt" >"$PRIVATE_DIR/v8.log"
uv run --no-sync python scripts/bench_bravo.py --successor \
  --deck "$BRAVO_DECK" --catalog "$catalog" --base "$V7_PATH" "$V7_SHA256" \
  --candidate "$PRIVATE_DIR/v8.pt" "$(tail -1 "$PRIVATE_DIR/v8.log")" \
  --seed 3100006000 --pairs 50 --workers 4 --output "$PRIVATE_DIR/v8-v7"
uv run --no-sync python -m fab_ai.eval.bravo_report "$PRIVATE_DIR/v8-v7"
```

追加学習したモデルの `training_seeds` には親モデルが記録していた学習シードも含めます。`--successor` は親の SHA-256 を照合し、両モデルの学習シードと評価範囲の重複を拒否します。過去の評価や戦略調整で使ったシードは別途除いてください。`candidate-base` は候補モデル側の成績です。

### ピッチ履歴を使う固定戦略との対戦

`--pitch` は候補モデルと `BravoPitch` の直接対戦です。従来の `BravoSparring` は v8 の教師として再現できるよう保存しています。対戦中の確定したステップだけを記録し、支払い可否の試行や非公開の手札を使いません。

- 自分の山札は未確認の部分を空欄にし、戻したカードを順に記録します。Bravo ミラーの Boulder Drop で手札から戻すカードは山札の上に置きます。
- 相手の同じターンのピッチは順不同の組として扱います。途中まで引いた場合、手札と未ドロー分の対応を残します。公開されたピッチや防御札で候補を絞り、伏せた札の種類は仮定しません。シャッフルや巻き戻し時は推定を破棄します。
- 通常防御を終える直前に残る1〜2点が対象です。どの手札候補にも Crush があり、今回の残り打点を防ぐことで次の Dominate の推定致死圏から外れる場合、青2枚を残せるなら追加防御します。次の最大4枚に赤 Staunch Response が見込める場合は従来の判断を維持します。相手の支払いと自分の正確なドロー枚数はここでは先読みしていません。

```bash
umask 077
uv run --no-sync python scripts/bench_bravo.py --pitch \
  --candidate "$V8_PATH" "$V8_SHA256" --deck "$BRAVO_DECK" \
  --catalog artifacts/cards_silver_age.json --seed 3100008000 --pairs 50 \
  --workers 4 --output "$PRIVATE_DIR/pitch"
uv run --no-sync python -m fab_ai.eval.bravo_report "$PRIVATE_DIR/pitch"
```

`candidate-pitch` はモデル側の成績です。`pitch_memory.inferred_decisions` は相手に手札があり、全候補が未知札を含まない固定戦略の判断回数です。複数の候補が残る場合も含み、正解率ではありません。`extra_blocks` は履歴を使って追加防御した回数です。

### 手札推定を攻撃とピッチ順に使う

`--planner` は候補モデルと `BravoPlanner` を対戦させます。以前の `--pitch` の防御判断を引き継ぎ、武器と攻撃札を選べる手番に次の比較を追加します。

- 公開情報から得た各手札候補で防御に出す札を列挙します。赤 Staunch Response は残りの札と浮いたリソースで2を払えるときに7点、6を払えるときに10点として扱います。Dominate 中に手札から通常防御した場合、手札のリアクションは併用できません。
- 支払いに使う札と防御札は反撃の手札から除きます。余ったリソースは同一ターンの次の攻撃まで持ち越し、次のターンの反撃には加算しません。
- Quicken か追加アクションポイントがあれば最大2撃の順列を比較します。攻撃に使うカードを支払いから除き、相手が最も有利に防御した場合の被害と反撃の強さを見積もります。追撃は実際の合法手から選び直します。
- ピッチを山札下に戻すときは順列を比較します。次に4枚引く場合と、手札を1〜3枚残す場合を想定し、青と支払い可能な Crush 持ち、赤 Staunch Response と支払い札が一緒になる順を優先します。

これは運用デッキ同士の比較用の近似です。未知札が残るときは、連続攻撃が可能な場合や赤 Staunch Response が候補にある場合に、未知枠をすべて赤またはすべて青の3防御札に置き換えた両ケースを試します。それ以外は従来の選択を維持します。装備防御、伏せたリアクションや全カードの効果は網羅しません。対戦自体の解決には Lean を使います。

```bash
umask 077
uv run --no-sync python scripts/bench_bravo.py --planner \
  --candidate "$V8_PATH" "$V8_SHA256" --deck "$BRAVO_DECK" \
  --catalog artifacts/cards_silver_age.json --seed 3100010000 --pairs 50 \
  --workers 4 --output "$PRIVATE_DIR/planner"
uv run --no-sync python -m fab_ai.eval.bravo_report "$PRIVATE_DIR/planner"
```

`candidate-planner` はモデル側の戦績です。`planning` の集計は固定戦略の判断回数です。`changed_vs_response` は支払い可能なリアクションを候補に含み、従来の初手と異なる手を選んだ回数です。リアクションだけが変更の理由とは限りません。`reordered` はピッチを戻すとき先頭の合法手以外を選んだ回数です。

### 支払い時のピッチ順を比較する

`--payment-search` は `BravoPlanner` を継承した `BravoPayment` と候補モデルを対戦させます。ターン終了時の戻し順は従来のままです。支払い時は Lean が返す必要額、現在のリソース、合法手ごとの獲得量を使い、支払いが成立するまでの順列を列挙します。選んだ列の最初の手を実行し、追加の選択を求められたら再計算します。対象は Bravo ミラーの通常のリソース払いです。気の支払いや支払い情報のない場面では従来の判断を使います。

追撃や起動後の攻撃が可能かを優先し、相手ターンの余りは反撃に数えません。手札とアーセナルから返せる打点、残る枚数、武器の追加打点、温存できる札、余剰、山札下へ戻す組み合わせを順に評価します。相手が残り4で手札・伏せ札・防御値のある装備がない場合は、4点の武器攻撃を手札枚数より優先します。これは公開情報からの見積もりで、実際の解決は Lean が行います。

```bash
set -e
umask 077
for mode in planner payment-search; do
  uv run --no-sync python scripts/bench_bravo.py "--$mode" \
    --candidate "$V8_PATH" "$V8_SHA256" --deck "$BRAVO_DECK" \
    --catalog artifacts/cards_silver_age.json --seed 3100011000 --pairs 50 \
    --workers 4 --output "$PRIVATE_DIR/$mode"
done
uv run --no-sync python -m fab_ai.eval.bravo_report "$PRIVATE_DIR/payment-search" \
  --planner-control "$PRIVATE_DIR/planner"
```

`matches.candidate-payment` はモデル側の成績です。`payment_vs_planner` は固定戦略側の新旧比較で、`loss_to_win` は旧版が負けて新版が勝った件数です。比較には入力条件と初期局面・座席が一致し、全ペアが揃った結果が必要です。

`planning.payment_choices` は複数のピッチ候補を比較した判断回数、`payment_sequences` はその時点ごとに列挙した順列の延べ数です。`payment_changes` はその場で従来の規則と異なる合法手を選んだ回数です。別の試合の手順と照合した件数ではありません。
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

練習対戦と棋譜の分岐再生では、AI が選んだカード、武器、能力、任意の追加コスト、可変コスト、ピッチを Lean の複製スロットで試します。ピッチ順のどれかで支払える場合はその手を残し、全経路で巻き戻る場合だけ候補から外して最確手または抽選で選び直します。人間の合法手、棋譜に記録した手の再生、手番の評価値は変更しません。

検証は1回の判断につき最大24ステップです。別の席や別の種類の判断に進んだ場合や上限に達した場合は、未確認の手を残します。全候補が失敗する途中の支払いでは、元の選択で Lean に巻き戻しを任せます。能力の起動が払える場合、その後の攻撃の支払いは攻撃を選ぶ時点で確認します。

配信と同じ Linux バイナリを用意し、非公開の学習環境で配信と同じ Bravo の正規化済み JSON を `FAB_SERVING_DECK` に設定します。ミラー単体のマニフェストを `FAB_MODEL_RELEASE`、非公開 R2 の読み取り専用設定を `FAB_MODEL_READER` に指定します。`ai/` で実行してください。

```sh
OMP_NUM_THREADS=1 uv run --no-sync python scripts/train_matchup.py "$OPPONENT_JSON" \
  --games 16 --iterations 4 --out "$PRIVATE_CHECKPOINT"
```

1 回の更新ごとに指定試合数を実行し、席 0 のヒューリスティック方策に対して Bravo の手だけを PPO で学習します。出力にはBravo の登録内容・装備・山札の SHA-256、対面ヒーロー ID、元のリリース、エンジン、試合数が含まれます。評価用には別のデッキやシードを使い、学習中の勝敗を強さの評価に使わないでください。

検証と承認を経た候補は `python -m fab_ai.model.release` で非公開 R2 に登録します。Worker の `FAB_MODEL_RELEASE` には既存のミラー用マニフェストに任意の `matchups` フィールドを追加します。値はヒーローの CardId をキー、同じエンジンに対応した配信用マニフェストを値とする JSON オブジェクトです。個々のモデルの再検証には各マニフェストを単独で渡します。

Lean がデッキを受理した後、対象のモデルだけを追加取得します。同じ Bravo と、対面別モデルが未登録のヒーローにはミラー用モデルを使います。登録したモデルの取得・ハッシュ・ヒーロー・運用デッキ照合に失敗した場合は開始を停止します。設定変更はコンテナと棋譜解析の互換性判定に影響します。切り戻しは直前のマニフェスト全体を復元してください。

運用デッキ変更時は旧対面モデルを外し、ミラー単体で切り替えてから新しいデッキで再学習した対面モデルを登録します。旧デッキの棋譜は盤面を閲覧できますが、現在のデッキでの解析と分岐は無効になります。

### Bravo ミラーの攻撃と致死防御の追加学習

上記の配信デッキ、ミラーのマニフェスト、読み取り専用の R2 設定を使います。保存された練習対戦は読み込みません。出力先はリポジトリの外の非公開ディレクトリにしてください。

```sh
OMP_NUM_THREADS=1 uv run --no-sync python scripts/train_endgame.py \
  --seed 70100 --games 24 --eval-games 12 --steps 40 --out "$PRIVATE_DIR/bravo-endgame.pt"
```

元のモデルの最確手で両席を動かし、Lean の別スロットで次の選択肢を比較します。

- 手札が2枚以下で、Bravo の能力起動と支払いの直後にパスを選ぶ場合、武器のコストを払って相手の防御選択まで進める手を優先します。
- 予測ダメージが残りライフ以上のとき、最大3枚の追加防御で予測値をライフ未満にできるなら、その最初の防御を防御終了より優先します。先頭の防御が防御値を持たず増加も見込めない装備の場合は、その例を除外します。リアクションなどによる後続の変化は評価に含みません。
- 手札が2枚以下で、提示された武器攻撃とカードプレイが全て、どのピッチ順でも支払いに失敗する場合、各支払い不能な手よりパスを優先します。支払いの探索は2枚までです。同じ局面に複数の比較が含まれる場合があります。

3種類の判断に同じ重みを与え、手の組ごとの順位を学習します。元の方策との KL ダイバージェンスにペナルティを設定し、行動スコアの計算部分だけを更新します。学習用の連続したシードに続く別のシードで評価局面を生成し、更新前後で同じ局面を使います。いずれかの種類の局面が不足すると処理は失敗します。試合数を増やして再実行してください。

出力の `total` は比較した手の組の数、`preferred_above_rejected` は優先した手が比較対象を上回った組数です。`greedy_preferred` と `greedy_rejected` はそれぞれの手が全合法手の中で最上位になった組数です。別の合法手を選ぶこともあります。これらは局面ごとの指標で、対戦勝率は別途評価してください。このコマンドは候補の保存までを行い、本番の配信設定は変更しません。

### 複数ターンの探索結果を学習する

`--planning` を追加すると、両席を同じモデルで動かした新規ミラー対戦で以下の6種類の手を比較します。上記の非公開 R2 のミラーから開始できます。前段の候補を継続学習する場合は、配信デッキに加えて非公開の候補と信頼できる SHA-256 を指定します。この場合は R2 の認証情報を使いません。親の学習・評価と異なるシードを選びます。

```sh
OMP_NUM_THREADS=1 uv run --no-sync python scripts/train_endgame.py --planning \
  --parent "$PRIVATE_DIR/bravo-endgame.pt" --parent-sha256 "$PARENT_SHA256" \
  --seed 91300 --games 12 --eval-games 4 --steps 16 --out "$PRIVATE_DIR/bravo-plan.pt"
```

| 指標 | 比較する判断 |
| --- | --- |
| arsenal | 別のカードを置く。候補がなければ置かない手とも比較 |
| retain | 非致死の攻撃に手札を切るか、手札を温存して防御を終えるか |
| order | 手札・アーセナルの攻撃や武器のどれを先に使うか。両方とも相手の防御に進んだ場合に限定 |
| dominate | 同じカードで攻撃し、Bravo の能力で Dominate が付いた場合と付かなかった場合 |
| lethal | 現在の予測ダメージが残りライフ以上のときの追加防御と防御終了 |
| resources | 異なるカードをピッチした後の支払いと、残った手札を使った展開 |

元の手の続きは自己対戦の記録から取得し、比較する手は同じ山札・手札の Lean スロットを複製して進めます。入力には各席の観測だけを使います。Dominate の比較では対象をピッチせず、能力の支払い後に同じカードを使います。そのほかの続きは両席のモデルの最確手です。攻撃順は初手を変えた後の展開を比較します。全攻撃順の総当たりは行いません。

自分のターンからは3ターン後、相手のターンからは2ターン後の最初の選択までを対象にし、途中で終局した場合は勝ちを +100、負けを −100、引き分けを 0 とします。継続中は判断した席から見たライフ差に、手札とアーセナルの合計枚数差の 0.75 倍を加えます。係数は試験用の仮定です。片方が64手を超えた比較、打ち切り、同点は捨てます。各試合で各種類から最大1組を採用します。

各判断に最大6回の分岐を試します。2手間の順位損失に、全合法手の中で探索が選んだ手への交差エントロピーを係数0.25で加えます。比較していない手がより良い可能性も残ります。

比較結果は特定の山札順と応手に依存します。更新前後の指標は固定した局面での順位であり、実戦での勝率や最善手を保証しません。
