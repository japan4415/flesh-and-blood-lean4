# Silver Age の Aurora 対 Ira

次のデッキリストを Silver Age の対戦画面に貼り付けて登録できます。FaBrary の印刷番号を収録し、ヒーロー以外の登録カードは Aurora が53枚、Ira が55枚です。Ira のメイン候補48枚からは対戦開始時に40枚を選びます。

- [Aurora の登録用リスト](../data/decks/aurora-silver-age.txt) · [FaBrary](https://fabrary.net/decks/01M8GV3BRG5KTWFCP146NCM6M8)
- [Ira の登録用リスト](../data/decks/ira-silver-age.txt) · [FaBrary](https://fabrary.net/decks/01M8K0MGYM9H8P30T31X8DFMYT)

`Extras` は登録カードに含めません。Embodiment of Lightning、Lightning Flow、Crouching Tiger はカード効果からゲーム中に生成されます。

## 両デッキで未実装だったカード

次の19種類を今回の実装対象としました。現在、両デッキの登録カードに未実装はありません。ピッチの異なる Seek Vengeance は別々の定義です。各行の Lean カードIDから定義を検索できます。

| デッキ | カード名 | Lean カードID | 実装した処理 |
|---|---|---|---|
| Aurora | Aurora | `AUR_001` | Lightning をプレイしたターンに Embodiment of Lightning を生成 |
| Aurora | Star Fall | `AUR_002` | Lightning のプレイに応じて武器攻撃を強化 |
| Aurora | Static Shock（赤） | `AUR_012_R` | Lightning のプレイ後、ヒーローへのヒットで秘術ダメージ |
| Aurora | Path of Same Ends（赤） | `OMN_065_R` | 秘術ダメージの結果または即時能力による Go Again |
| Aurora | Visionary of Orbits（赤） | `OMN_151_R` | ヒット時、墓地のインスタントを選んでデッキの底に置く |
| Aurora | Flowing Stormstrike（赤） | `OMN_152_R` | 攻撃の強化とヒット時の Lightning Flow 生成 |
| Aurora | Sigil of Voltaris（青） | `PEN_237_B` | アリーナへの出入りで秘術ダメージ、自分のアクションフェイズ開始時に破壊 |
| Aurora | Burn Up // Shock（赤） | `ROS_012_R` | 両面を選択してプレイし、それぞれのタイミングで秘術ダメージ |
| Aurora | Flash of Brilliance | `ROS_072` | 防御時、Lightning を捨てて自分のオーラ1つを持ち主の手札に戻す |
| Aurora | Second Strike（赤） | `ROS_101_R` | そのターンにダメージを与えていれば攻撃を強化し、Go Again を得る |
| Aurora・Ira | Arcane Polarity（赤） | `ROS_231_R` | そのターンに受けた秘術ダメージに応じたライフ回復 |
| Aurora | Jack Be Nimble（赤） | `SEA_201_R` | Nimblism の追放による攻撃強化とヒット時の一時的なアイテム奪取 |
| Ira | Seek Vengeance（赤） | `ASR_012_R` | Edge of Autumn の直後に Combo で Go Again を得る |
| Ira | Seek Vengeance（青） | `ASR_022_B` | Edge of Autumn の直後に Combo で Go Again を得る |
| Ira | Legacy of Ikaru（青） | `ASR_026_B` | Ninja の攻撃を強化し、直前の攻撃が Edge of Autumn ならヒット時にドロー |
| Ira | Tearing Shuko | `DYN_046` | 次にプレイする Crouching Tiger を強化 |
| Ira | Mask of the Swarming Claw | `PEN_030` | 自分がコントロールするチェインリンク数で Spellvoid を算定 |
| Ira | Double Cross Strap | `PEN_031` | 同じチェインで2回以上ヒットした後にリソースを獲得 |
| Ira | Blood Scent | `TCC_080` | Crouching Tiger で攻撃したターンにリソースを獲得 |

ASR009 の Flying Kick は既存の `IRA_007_R` と同じカードです。再録番号から既存定義に解決されます。

## ほかのカードの未実装一覧

[未実装カード一覧](unimplemented-cards.md) にセット別のカード名、印刷番号、Lean カードID、実装状況を掲載しています。カード定義を変更したときは `uv run --no-project scripts/coverage.py` で更新できます。
