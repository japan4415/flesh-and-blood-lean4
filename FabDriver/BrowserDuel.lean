module

public import FabDriver.Run
public import FabDriver.DuelLog
import FabDriver.DuelDetails
import FabDriver.DecisionProgress
public import Fab.Tournament.Match

public section

namespace FabDriver

open Fab

/-- Host-side state for one browser duel. Randomness advances only on accepted transitions. -/
structure BrowserDuel where
  /-- Authoritative Lean engine state. -/
  game : GameState
  /-- Randomness for chance frames. -/
  rng : Rng
  /-- Public transition history for both seats. -/
  log : DuelLog := {}

private def draftChoice (draft : BoosterDraft.State) (seat : PlayerId)
    (hero : CardId) : Option BoosterDraft.DeckChoice := do
  let picks ← (draft.view seat).bind (·.drafted)
  let heroDef ← draft.db.find? hero
  let allowed id := decide (CardAllowedForHero draft.db heroDef id)
  let count := picks.countP fun id => allowed id && (draft.db.find? id).any CardDef.isDeckCard
  let weapons := draft.product.basics.filter fun id => allowed id && (draft.db.find? id).any CardDef.isWeapon
  let basics := weapons ++ List.replicate (30 - count) ⟨"WTR_224_Y"⟩
  let choice : BoosterDraft.DeckChoice := ⟨hero, basics⟩
  let _ ← (draft.deck seat choice).toOption
  return choice

/-- Young heroes available to this seat for a duel from its completed WTR draft. -/
def browserDraftHeroes (draft : BoosterDraft.State) (seat : UInt32) : String :=
  let options := draft.product.basics.filter fun id =>
    (draft.db.find? id).any CardDef.isYoungHero && (draftChoice draft ⟨seat.toNat⟩ id).isSome
  String.intercalate " " (options.map (·.val))

private def chanceInput (duel : BrowserDuel) : Option (ActionKind × Rng) :=
  match duel.game.pending with
  | .chanceFirstPlayer :: _ =>
    let (i, rng) := duel.rng.nextNat duel.game.playerCount
    some (.chanceFirstChooser ⟨i⟩, rng)
  | .chanceShuffle zone :: _ =>
    let (order, rng) := duel.rng.shuffle (duel.game.zone zone)
    some (.shuffleOrder order, rng)
  | .chanceShufflePrefix zone count :: _ =>
    let (order, rng) := duel.rng.shuffle ((duel.game.zone zone).take count)
    some (.shuffleOrder order, rng)
  | .chanceDie6 .. :: _ =>
    let (roll, rng) := duel.rng.nextNat 6
    some (.die6Roll (roll + 1), rng)
  | .chanceEffect _ _ _ _ (first :: rest) :: _ =>
    let (index, rng) := duel.rng.nextNat (first :: rest).length
    some (.pickMode index, rng)
  | _ => none

private def chance : Nat → BrowserDuel → Option BrowserDuel
  | 0, _ => none
  | n + 1, duel =>
    match chanceInput duel with
    | none => some duel
    | some (kind, rng) => do
      let result ← (step 2048 duel.game ⟨.chance, kind⟩).toOption
      chance n ⟨result.1, rng, duel.log.record duel.game result.1 result.2⟩

/-- Start a browser game from registered card-pools and an explicit format. -/
def startConstructedBrowserDuel (cfg : GameConfig) (db : CardDB) (first second : DeckList)
    (seed : UInt32) : Option BrowserDuel := do
  let game ← GameState.initial cfg db [first, second]
  chance 16 ⟨game, ⟨seed.toUInt64⟩, {}⟩

/-- Start a Swiss best-of-one game from two seats' drafted cards and basic supplies. -/
def startBrowserDuel (draft : BoosterDraft.State) (firstSeat secondSeat : Nat) (first second : String)
    (seed : UInt32) : Option BrowserDuel := do
  let a : PlayerId := ⟨firstSeat⟩
  let b : PlayerId := ⟨secondSeat⟩
  let first ← draftChoice draft a ⟨first⟩
  let second ← draftChoice draft b ⟨second⟩
  let game ← GameState.initialDraft draft (a, first) (b, second) MatchState.swissBo1.gameConfig.ruleSet
  chance 16 ⟨game, ⟨seed.toUInt64⟩, {}⟩

private def triggerModeSummary (s : GameState) (effect : Effect) : Option String := do
  let .seq effects := effect | none
  let labels ← effects.toList.mapM fun
    | .prim (.eachHeroCreatesToken token) =>
      (s.cards.find? token).map fun card => card.front.name ++ " を作る"
    | .prim .drawForEachHero => some "1枚引く"
    | .prim .gainLifeForEachHero => some "ライフを1得る"
    | _ => none
  return if labels.isEmpty then "効果を選ばない" else "全員が " ++ String.intercalate "・" labels

private def lifeTokenPayment? : Effect → Option Int
  | .seq (.cons (.prim (.loseLife .controller (.const amount)))
      (.cons (.prim (.createToken .controller _ count _)) .nil)) =>
    if amount == Int.ofNat count then some amount else none
  | _ => none

private def choiceColorName : ColorStrip → String
  | .red => "赤"
  | .yellow => "黄"
  | .blue => "青"

private def tokenModeSummary (s : GameState) (mode : Effect) : Option String := do
  let label : Effect → Option String
    | .prim (.finishTokenEntry _ token count cranked _ _ _ _)
    | .prim (.equipmentOperation (.resumeTokenEntry _ token count cranked _ _ _ _ _)) =>
      (s.cards.find? token).map fun card =>
        let creation := s!"{card.front.name}を {count} 個作成"
        if cranked == 0 then creation else creation ++ s!"（{cranked} 個の Crank を適用）"
    | _ => none
  match mode with
  | .seq effects =>
    let labels ← effects.toList.mapM label
    if labels.isEmpty then none else some (String.intercalate "・" labels)
  | _ => label mode

private def actionPreview (s : GameState) : ActionKind → String × Option ObjId × String
  | .pickFirstPlayer p => ("first", none, toString p.n)
  | .loadoutEquip id => ("equip", some id, "")
  | .loadoutToDeck id => ("deck", some id, "")
  | .loadoutDone => ("ready", none, "")
  | .pass => ("pass", none, "")
  | .playCard id instant mode =>
    let title := match mode with
      | .left => if instant then "instant" else "play"
      | .right => "play-right"
      | .both => "meld"
    (title, some id, "")
  | .attackWeapon id => ("attack", some id, "")
  | .activateAbility obj idx target second =>
    let material := target.filter fun _ => (activationOptions s obj)[idx]?.any fun
      | (.activated _ _ _ costs _ _ _, _) => (mixedActivationFilter? costs).isSome
      | _ => false
    let detail := material.map (fun id =>
      let name := (s.objectFace? id).map (·.name) |>.getD "アライ"
      match s.locate id with
      | some (.player _ .hand) => name ++ "を捨てる"
      | _ => name ++ "を破壊する") |>.getD (String.intercalate " " ([toString (idx + 1)] ++
        ([target, second].filterMap id |>.map fun o => toString o.n)))
    ("ability", some obj, detail)
  | .defendCard id => ("defend", some id, "")
  | .defendDone => ("defendDone", none, "")
  | .pitchCard id => ("pitch", some id, "")
  | .cancelPlay => ("cancel", none, "")
  | .pickMode idx =>
    match s.pending with
    | .chooseMode _ layer _ _ _ :: _ =>
      let label := (s.cardDefOf? layer).bind (·.front.playEffect) |>.bind fun effect =>
        effect.modes[idx]?.bind (·.label)
      ("mode", none, label.getD (toString (idx + 1)))
    | .chooseTriggerMode _ _ trigger :: _ =>
      let label := (trigger.modes[idx]?.bind (triggerModeSummary s)).getD (toString (idx + 1))
      ("mode", none, trigger.sourceLki.name ++ " · " ++ label)
    | .chooseModal _ source _ _ modes _ :: _ =>
      match modes[idx]? with
      | some (.prim (.prepareGraveyardPlay (.optionallyPlayWithoutBaseResources _ (some id)))) =>
        let name := (s.objectFace? id).map (·.name) |>.getD "選んだカード"
        ("mode", some id, name ++ "を墓地からプレイ可能にする")
      | some (.grant (.player (.seated player)) (.nextClashRevealBonus power _) .thisTurn) =>
        let hero := s.heroTargetObject? player
        let name := (hero.bind s.objectFace?).map (·.name) |>.getD ("プレイヤー " ++ toString (player.n + 1))
        ("mode", hero, name ++ "の次の Clash の公開カードにパワー+" ++ toString power)
      | some (.prim (.permanentControl (.nameAndReturnAura _ (some (id, name))))) =>
        ("mode", some id, name ++ "を手札に戻す")
      | some (.seq (.cons (.prim (.moveCard .self_ .deck .bottom true))
          (.cons (.prim (.moveCard (.declared id) .deck .bottom true)) .nil))) =>
        let name := (s.objectFace? id).map (·.name) |>.getD "選んだカード"
        ("mode", some id, name ++ "を一番下に置く")
      | some (.seq (.cons (.prim (.moveCard (.declared id) .deck .bottom true))
          (.cons (.prim (.moveCard .self_ .deck .bottom true)) .nil))) =>
        let name := (s.objectFace? id).map (·.name) |>.getD "選んだカード"
        let moving := (s.objectFace? source).map (·.name) |>.getD "このカード"
        ("mode", some id, moving ++ "を一番下に置く（" ++ name ++ "と一緒に）")
      | some (.prim (.moveCard (.declared id) .deck .bottom true)) =>
        let name := (s.objectFace? id).map (·.name) |>.getD "選んだカード"
        ("mode", some id, name ++ "をデッキの下に置く")
      | some (.prim (.choosePermanentsToDestroy _ _ selected ..)) =>
        if idx == 0 then ("confirm", none, "") else ("destroySelect", selected.getLast?, "")
      | some (.prim (.arcaneDamageToMany (.livingObjects _ _ (some id))))
      | some (.prim (.attackHitReward (.damageAllAllies _ (some id)))) =>
        ("arcaneFirst", some id, "")
      | some (.prim (.transform (.becomeLivingLegendHero _ (some hero)))) =>
        ("nameCard", none, ((s.cards.find? hero).map (·.front.name)).getD (toString (idx + 1)))
      | some (.prim (.heroGroup (.banishHandForPower _ _ _ (some card)))) =>
        ("mode", some card, "手札から追放する")
      | some (.prim (.destroy (.declared id))) =>
        ("destroySelect", some id, "")
      | some (.prim (.equipmentOperation (.resumeTokenEntry ..)))
        | some (.prim (.equipmentOperation (.resumeExposedFrostbite ..))) =>
        ("mode", none, "Frostbiteを生成する")
      | some (.prim (.banish (.declared id) false)) =>
        if modes.any (fun
          | .prim (.equipmentOperation (.resumeTokenEntry ..))
            | .prim (.equipmentOperation (.resumeExposedFrostbite ..)) => true
          | _ => false) then
          ("mode", some id, "追放してFrostbiteの生成を置き換える")
        else ("mode", none, toString (idx + 1))
      | some (.prim (.nameCardForChain (some name))) =>
        ("nameCard", none, name)
      | some (.prim (.concealPublicCards (.choose _ cards))) =>
        ("mode", cards.getLast?, "裏向きにする")
      | some (.prim (.concealPublicCards (.finish choice cards))) =>
        if choice.optional && idx == 0 then ("confirm", none, "")
        else ("mode", cards.getLast?, "裏向きにする")
      | some (.prim (.clash _ _ _ (some comparison) _)) =>
        if comparison.selectedGold.isSome then ("mode", none, "Goldを破壊して再対決")
        else ("mode", none, toString (idx + 1))
      | some (.prim (.clash _ _ _ none (some effectId))) =>
        let source := (s.activeEffects.find? (·.id == effectId)).map (·.source)
        ("mode", source, "The Old Switcherooを適用")
      | some (.seq (.cons (.prim (.crowdRespond _ .boo)) (.cons (.prim (.clash _ _ _ _ _)) .nil))) =>
        ("mode", none, "Overturn the Resultsを適用")
      | some (.seq (.cons (.prim (.putChosenDeckCardsOnBottom _ [card])) (.cons (.prim (.clash _ _ _ _ _)) .nil))) =>
        let name := (s.objectFace? card).map (·.name)
        ("mode", some card, name.getD "公開したカードをデッキの下へ")
      | some (.prim (.lookAtDeckTop _ (.askColorGuess color _))) =>
        ("mode", none, choiceColorName color)
      | some (.prim (.lookAtDeckTop _ (.checkColorGuess color _ _ same))) =>
        ("mode", none, choiceColorName color ++ if same then "だと思う" else "ではないと思う")
      | some (.prim (.destroyCards _ (.chooseCostBoundedAuraAndTokens _ selected)))
      | some (.prim (.destroyCards _ (.collectPermanents _ _ _ selected ..)))
      | some (.prim (.destroyCards _ (.namedAuraTokensForAttack _ selected))) =>
        ("destroySelect", selected.getLast?, "")
      | some (.prim (.heroGroup (.declarePhysicalDamageThreshold _ (some amount) true))) =>
        ("confirm", none, "宣言する値 " ++ toString amount)
      | some (.prim (.heroGroup (.declarePhysicalDamageThreshold _ _ false))) =>
        ("mode", none, toString (idx - 1) ++ " を入力")
      | some (.prim (.heroGroup (.settleAttackPowerReplacement _ _ _ _ reduceFirst)))
      | some (.seq (.cons (.prim (.heroGroup (.settleAttackPowerReplacement _ _ _ _ reduceFirst))) _))
      | some (.prim (.heroGroup (.settleContinuousAttackPowerReplacement _ _ _ _ (some reduceFirst)))) =>
        ("mode", none, if reduceFirst then "攻撃力の増加を減らす効果を先に適用" else "攻撃力の増加を大きくする効果を先に適用")
      | some (.prim (.heroGroup (.settleContinuousAttackPowerReplacement _ _
          (((source, _, _), power, _) :: _) _ none))) =>
        let name := ((s.objectFace? source).map (·.name)).getD "攻撃力"
        ("mode", none, s!"{name}の +{power} を先に適用")
      | some (.prim (.returnChosenDefendingCard id _ _)) =>
        ("returnDefender", some id, "")
      | some (.prim (.randomHandMove _ _ (.guessNamedCard _ (.declareName name)) _)) =>
        ("nameCard", none, name)
      | some (.prim (.banishedCardEffect (.declarePlayPermission none))) =>
        ("mode", none, "既存の許可でプレイする")
      | some (.prim (.banishedCardEffect (.declarePlayPermission (some provider)))) =>
        let name := ((s.objectFace? provider).map (·.name)).orElse fun _ =>
          (s.cardPlaysThisTurn.find? (·.object == provider)).bind (·.names.head?)
        ("mode", none, (name.getD ("プレイ許可 " ++ toString (idx + 1))) ++ "の効果でプレイする")
      | some (.prim (.banishedCardEffect (.pitchOrBanishHand _ _ (.select [])))) =>
        ("mode", none, "Pitch two red cards")
      | some (.prim (.banishedCardEffect (.pitchOrBanishHand _ _ .banish))) =>
        ("mode", none, "Banish your hand")
      | some (.prim (.banishedCardEffect (.pitchOrBanishHand _ _ (.select selected)))) =>
        let name := selected.getLast?.bind s.objectFace? |>.map (·.name)
        ("mode", none, name.getD (toString (idx + 1)))
      | some (.prim (.equipmentOperation (.equipFromInventory _ (some (id, slot))))) =>
        let name := (s.cardDefOf? id).map (·.front.name) |>.getD ""
        let position := match slot with
          | some .head => "頭"
          | some .chest => "胴"
          | some .arms => "腕"
          | some .legs => "脚"
          | none => "武器"
        ("mode", none, name ++ "（" ++ position ++ "）")
      | some (.prim (.equipmentOperation (.equipProto (some id)))) =>
        ("mode", none, (s.objectFace? id).map (·.name) |>.getD (toString (idx + 1)))
      | some (.prim (.equipmentOperation (.putSourceUnderEvo (some id)))) =>
        ("mode", none, (s.objectFace? id).map (·.name) |>.getD (toString (idx + 1)))
      | some (.prim (.equipmentOperation (.chooseEvoBreakerMaterials _ selected))) =>
        let id := selected.getLast?
        let kind := match id.bind s.locate, (id.bind s.obj?).map (·.kind) with
          | some .stack, _ => " on the stack"
          | _, some (.token _) => " token"
          | _, _ => ""
        ("mode", none, "Add Hyper Driver" ++ kind)
      | some (.prim (.equipmentOperation (.equipEvoBreaker _ selected))) =>
        ("mode", none, "Equip with " ++ toString selected.length ++ " Hyper Drivers")
      | some (.prim (.equipmentOperation (.destroyEvoMaterial _ (some (.physical id))))) =>
        ("mode", none, (s.objectFace? id).map (·.name) |>.getD (toString (idx + 1)))
      | some (.prim (.equipmentOperation (.destroyEvoMaterial _ (some (.token _))))) =>
        ("mode", none, "Hyper Driver token")
      | some .nop =>
        if modes.any (fun | .prim (.permanentControl (.nameAndReturnAura _ (some _))) => true | _ => false) then
          ("mode", none, "オーラを戻さない")
        else if modes.any (fun | .prim (.equipmentOperation (.equipFromInventory _ _)) => true | _ => false) then
          ("mode", none, "装備を終える")
        else if modes.any (fun | .prim (.equipmentOperation (.equipEvoBreaker _ _)) => true | _ => false) then
          ("mode", none, "Skip transformation")
        else if modes.any (fun | .prim (.equipmentOperation (.destroyEvoMaterial _ _)) => true | _ => false) then
          ("mode", none, "Keep the materials")
        else if modes.any (fun effect => (lifeTokenPayment? effect).isSome) then
          ("mode", none, "ライフを支払わない")
        else ("mode", none, toString (idx + 1))
      | some effect =>
        let detail := (lifeTokenPayment? effect).map (fun amount => "ライフを" ++ toString amount ++ "点支払う")
        ("mode", none, (detail.orElse fun _ => tokenModeSummary s effect).getD (toString (idx + 1)))
      | none => ("mode", none, toString (idx + 1))
    | _ => ("mode", none, toString (idx + 1))
  | .pickHeroTarget p => ("heroTarget", none, toString p.n)
  | .pickWeaponTarget id => ("weaponTarget", some id, "")
  | .pickObjectTarget id =>
    let isAlternativeCost : Bool := match s.pending with
      | .choosePermanentCost _ layer .. :: _ =>
        (s.layerMeta.get? layer.n).any (·.permanentResourceAlternative.isSome)
      | _ => false
    let stage := match s.pending with
      | .choosePlayObject _ layer _ mode .. :: _ =>
        let specs := ((s.cardDefOf? layer).map (cardPlayTargets · mode)).getD []
        if (pairedLivingTargetSpecs specs).isSome then
          if (s.layerMeta.get? layer.n).any (fun info => !info.playLivingTargets.isEmpty) then "2つ目" else "1つ目"
        else ""
      | _ => ""
    (if isAlternativeCost then "handCost" else "objectTarget", some id, stage)
  | .pickMay yes =>
    let detail := match s.pending with
      | .chooseOptionalPlayCost _ _ _ _ _ (.permanentsInsteadOfResources _ filter count _) :: _ =>
        if yes then toString count ++ " × " ++ String.intercalate " / " filter.nameIn else ""
      | .chooseOptionalPlayCost _ _ _ _ _ (.destroyPermanents filter count) :: _ =>
        let name := if filter.goldObject then "ゴールド"
          else if filter.nameIn.isEmpty then "パーマネント" else String.intercalate " / " filter.nameIn
        if yes then name ++ " " ++ toString count ++ "枚を破壊" else ""
      | _ => ""
    (if yes then "yes" else "no", none, detail)
  | .pickVariableResources x => ("resources", none, (x.map toString).getD "-")
  | .handToDeckPick id => ("handToDeck", some id, "")
  | .pickDiscardCard id => ("discard", some id, "")
  | .pickShuffleCard id => (if id.isSome then "select" else "confirm", id, "")
  | .pickHandCostCard id => ("handCost", some id, "")
  | .pickGraveyardCost id => (if id.isSome then "graveCost" else "no", id, "")
  | .optPick top id => (if top then "top" else "bottom", id, "")
  | .arsenalPut id => ("arsenal", some id, "")
  | .arsenalSkip => ("skipArsenal", none, "")
  | .pitchReturnPick id => ("pitchReturn", some id, "")
  | .concede => ("concede", none, "")
  | .offerDraw => ("offerDraw", none, "")
  | .acceptDraw => ("acceptDraw", none, "")
  | .declineDraw => ("declineDraw", none, "")
  | .pickTriggerStart p =>
    let action := match s.pending with
      | .chooseDieRerollStart .. :: _ => "rerollStart"
      | _ => "triggerStart"
    (action, none, toString p.n)
  | .pickTrigger trigger hero equipment secondTarget =>
    if s.pendingTriggers.any (fun t => t.id == trigger && t.livingTarget.any (·.maxCount == some 2)) then
      if equipment.isNone then ("triggerNoTarget", none, "")
      else
        let second := (secondTarget.bind s.objectFace?).map (·.name) |>.getD ""
        ("triggerLivingTarget", equipment, second)
    else
      let copyTarget := hero.bind fun player =>
        if s.pendingTriggers.any (fun pending => pending.id == trigger && pending.effect.needsHeroObjectDeclaration) then do
          let target ← s.heroTargetObject? player
          let face ← s.objectFace? target
          return (player, face.name)
        else none
      match copyTarget with
      | some (player, name) => ("copyHeroTarget", none, toString player.n ++ " " ++ name)
      | none => ("trigger", equipment, toString trigger ++ " " ++ ((hero.map (toString ∘ (·.n))).getD "-"))
  | .pickTriggerGraveyardCard id => ("graveTarget", some id, "")
  | .pickReplacement choice =>
    match s.pending, choice with
    | .choosePitchResourceReplacement .. :: _, some id =>
      let source : ObjId := ⟨id⟩
      let name := ((s.objectFace? source).map (·.name)).getD "ピッチの置換効果"
      ("replacement", some source, s!"{name}を先に適用")
    | .chooseDieReroll .. :: _, none => ("keepDice", none, "")
    | .chooseDieReroll .. :: _, some id =>
      let name := ((s.objectFace? ⟨id⟩).map (·.name)).getD ""
      ("reroll", none, name)
    | .chooseReplacement _ .standard _ _ :: .arcaneDamage _ _ _ (.readRewardStarter ..) _ :: _, some seat =>
      let hero := (s.heroTargetObject? ⟨seat⟩).bind s.objectFace? |>.map (·.name)
      let name := hero.map (fun name => "（" ++ name ++ "）") |>.getD ""
      ("replacement", none, s!"プレイヤー {seat + 1}{name}のトークン置換を先に適用")
    | .chooseReplacement _ .standard _ _ :: .arcaneDamage _ _ damage (.readRewardAmount index _ _) _ :: _, some count =>
      let token := (damage.preventionRewards[index]?.map (·.2.1)).bind s.cards.find?
      let name := (token.map (·.front.name)).getD "トークン"
      ("replacement", none, s!"{name}を {count} 個作成")
    | .chooseReplacement _ .standard _ _ :: .arcaneDamage _ _ _ .readStandardStarter _ :: _, some seat =>
      let title := (s.heroTargetObject? ⟨seat⟩).bind s.objectFace? |>.map (·.name)
      let player := s!"プレイヤー {seat + 1}"
      ("replacement", none, s!"{player}{(title.map (fun name => "（" ++ name ++ "）")).getD ""}の置換を先に適用")
    | .chooseReplacement _ .standard _ _ :: .arcaneDamage _ _ _ (.chooseShatter ..) _ :: _, some id =>
      let equipment : ObjId := ⟨id⟩
      let name := ((s.objectFace? equipment).map (·.name)).getD "装備"
      ("replacement", some equipment, s!"{name}を破壊")
    | .chooseReplacement _ .standard _ _ :: .arcaneDamage _ _ _ (.chooseShatter ..) _ :: _, none =>
      ("replacement", none, "Shatterを見送る")
    | .chooseReplacement _ .standard _ _ :: .arcaneDamage _ effects _ (.standardGroup ..) _ :: _, some id =>
      let label := match (effects.find? (·.id == id)).map (·.action) with
        | some (.raiseSmallDamage minimum) => s!"ダメージを {minimum} にする"
        | some (.shatterEquipment _) => "Shatterで防御中の装備を破壊"
        | some (.ampDamage amount) | some (.increaseCardArcaneDamage _ amount) => s!"ダメージを {amount} 増やす"
        | some (.modifyDamage delta) =>
          if delta < 0 then s!"ダメージを {(-delta).toNat} 減らす" else s!"ダメージを {delta} 増やす"
        | _ => "ダメージへの置換を適用"
      ("replacement", none, label)
    | .chooseReplacement _ .standard _ _ :: _, none =>
      ("replacement", none, "残りの任意効果を見送る")
    | .chooseReplacement .. :: .arcaneDamage _ _ _ (.chooseBarrierAmount _) _ :: _, some amount =>
      ("arcaneBarrierAmount", none, toString amount)
    | .chooseReplacement .. :: .arcaneDamage _ effects damage .readChoice _ :: _, some id =>
      match effects.find? (·.id == id) with
      | some { action := .variableArcaneBarrierPrevent, source, .. } =>
        ("variableArcaneBarrier", some source, "")
      | some { action := .preventAllFromAlly _, source, .. } =>
        let name := ((s.objectFace? source).map (·.name)).orElse fun _ =>
          (s.cardPlaysThisTurn.find? (·.object == source)).bind (·.names.head?)
        ("replacement", none, (name.map (· ++ "で防ぐ")).getD "すべてのダメージを防ぐ")
      | some { action := .counterPrevent _ _, source, .. } =>
        if damage.livingTarget.isSome then
          let name := (s.objectFace? source).map (·.name ++ "の")
          ("replacement", none, name.getD "" ++ "カウンターを取り除いて防ぐ")
        else ("replacement", none, toString id)
      | _ => ("replacement", none, toString id)
    | .chooseReplacement .. :: .arcaneDamage _ _ _ (.selectPermanent ..) _ :: _, some id =>
      ("destroySelect", some ⟨id⟩, "")
    | _, _ => ("replacement", none, (choice.map toString).getD "-")
  | _ => ("choose", none, "")
private def visibleObjects (s : GameState) (zone : Zone) : VisibleZone → List (Option (ObjId × Object))
  | .countOnly _ => []
  | .entries entries => entries.zip (s.zone zone) |>.map fun (visible, obj) =>
    match visible with
    | some (.faceUp o) => some (obj, o)
    | _ => none

private def visibleCardId (s : GameState) (id : ObjId) (obj : Object) : Option CardId :=
  let copied := (s.copiedObjectFace? id).bind fun face =>
    s.cards.cards.find? fun card => card.front == face || card.back == some face
  (copied.map (·.id)).or (obj.kind.cardId?)

private def shownCard (known : List (ObjId × CardId)) (id : ObjId) (obj : Object) : Option CardId :=
  match obj.kind with
  | .layer source .. | .attackProxy source _ => known.lookup source
  | _ => known.lookup id

private def zoneRow (s : GameState) (known : List (ObjId × CardId))
    (zone : Zone) (name : String) (visible : VisibleZone) : String :=
  let data := match visible with
    | .countOnly count => [toString count, ""]
    | .entries entries =>
      let labels := (visibleObjects s zone visible).map fun entry =>
        (entry.map fun (id, obj) => toString id.n ++ ":" ++
          ((shownCard known id obj).map (·.val)).getD "?").getD "-"
      [toString entries.length, String.intercalate " " labels]
  String.intercalate "\t" (["z", name] ++ data)

private def resultName (p : PlayerId) : Option GameResult → String
  | some (.won players) => if players.contains p then "win" else "loss"
  | some (.draw _) => "draw"
  | none => "-"

private def fillerIndex (actions : List Action) : Nat := actions.length

private def fillDeck (p : PlayerId) : Nat → GameState → Option GameState
  | 0, _ => none
  | n + 1, s =>
    if loadoutCanFinish s p then some s
    else do
      let action ← (legalFrameActions s).find? fun action =>
        action.actor == .player p && match action.kind with | .loadoutToDeck _ => true | _ => false
      let next ← (step 2048 s action).toOption
      fillDeck p n next.1

private def canFill (s : GameState) (p : PlayerId) : Bool :=
  s.pending.head? == some (.chooseLoadout p) && !loadoutCanFinish s p

/-- Submit an index in the requesting player's current list of legal actions. -/
def browserDuelMove (duel : BrowserDuel) (seat index : UInt32) : Option BrowserDuel := do
  if seat ≥ 2 then none else do
    let p : PlayerId := ⟨seat.toNat⟩
    let s := duel.game
    let actions := legalActionsFor p s
    if index.toNat == fillerIndex actions && canFill s p then
      let count := match s.config.format.spec.deckSize with | .exact n | .atLeast n => n
      let next ← fillDeck p (count + 1) s
      return { duel with game := next }
    else
      let action ← actions[index.toNat]?
      let next ← (step 2048 s action).toOption
      let log := duel.log.record s next.1 next.2 (action.kind == .pass)
      chance 16 { duel with game := next.1, log }

/-- Encode the requesting player's board projection and legal controls for a browser duel. -/
def browserDuelView (duel : BrowserDuel) (seat : UInt32) : String :=
  if seat ≥ 2 then "" else
    let s := duel.game
    let p : PlayerId := ⟨seat.toNat⟩
    let q : PlayerId := ⟨1 - p.n⟩
    let observed := view p s
    let assets := s.poolOf p
    let actions := legalActionsFor p s
    let playerField (id : Option PlayerId) := (id.map (toString ∘ (·.n))).getD "-"
    let acting := match (legalFrameActions s).head?.map (·.actor) with
      | some (.player who) => some who
      | _ => none
    let phase := match s.phase with
      | .setup => "setup" | .startPhase => "startPhase"
      | .actionPhase => "actionPhase" | .endPhase => "endPhase"
    let header := String.intercalate "\t" ["v", phase, toString s.turn,
      playerField s.active, playerField acting, toString (s.lifeOf p), toString (s.lifeOf q),
      toString assets.resources, toString assets.actionPoints, toString assets.chi, resultName p s.result]
    let progress := match decisionProgress s p actions with
      | none => []
      | some (.selection count limit automatic _) =>
        [s!"u\tselection\t{count}\t{limit}\t{automatic}"]
      | some (.payment resources chi yields) =>
        let gains := yields.map fun (id, r, c) => s!"{id.n}:{r}:{c}"
        [s!"u\tpayment\t{resources}\t{chi}\t" ++ String.intercalate " " gains]
    let combat := s.combat.bind fun cc => cc.activeLink?.map fun link =>
      String.intercalate "\t" ["c", toString (observed.attackPower.getD 0), toString (linkTotalDefense s link),
        combatStepStr cc.step, ((combatDamage? s cc).map toString).getD "-"]
    let dice := match s.pending with
      | .chooseDieRerollStart _ batch rolled _ :: _ | .chooseDieReroll _ batch rolled _ _ :: _ =>
        ["d\t" ++ toString batch.controller.n ++ "\t" ++ String.intercalate " " (rolled.map toString)]
      | _ => []
    let namedZones : List (String × ZoneKind) := [
      ("hero", .hero), ("head", .head), ("chest", .chest), ("arms", .arms), ("legs", .legs),
      ("weapon", .weapon), ("permanent", .permanent), ("deck", .deck), ("hand", .hand),
      ("arsenal", .arsenal), ("pitch", .pitch), ("graveyard", .graveyard),
      ("banished", .banished), ("inventory", .inventory), ("soul", .soul)]
    let named := ([(p, "self"), (q, "opponent")].flatMap fun (who, side) =>
      namedZones.map fun (name, kind) => (side ++ "." ++ name, Zone.player who kind)) ++
      [("chain", .combatChain), ("stack", .stack)]
    let zones := named.map fun (name, zone) => (name, zone, viewZone p s zone)
    let inspection := match s.pending with
      | .chooseShuffleCards chooser 0 [] [] false (some choice) :: _ =>
        if chooser == p && !choice.searchesDeck && choice.viewedCards.isSome &&
            !observed.selectionChoices.isEmpty then
          let cards := observed.selectionChoices.map fun (id, card) => s!"{id.n}:{card.val}"
          [String.intercalate "\t" ["z", "inspection", toString cards.length, String.intercalate " " cards]]
        else []
      | _ => []
    let known := observed.deckTop.toList ++ observed.selectionChoices ++ (zones.flatMap fun (_, zone, visible) =>
      (visibleObjects s zone visible).filterMap fun entry => do
        let (id, obj) ← entry
        let card ← visibleCardId s id obj
        return (id, card))
    let moves := actions.zipIdx.map fun (action, index) =>
      let (kind, obj, info) := actionPreview s action.kind
      let id := (obj.map (toString ∘ (·.n))).getD "-"
      let card := ((obj.bind fun id => known.lookup id).map (·.val)).getD "-"
      String.intercalate "\t" ["a", toString index, kind, id, card, info]
    let fill := if canFill s p then ["a\t" ++ toString (fillerIndex actions) ++ "\tfill\t-\t-\t"] else []
    let rows := zones.map fun (name, zone, visible) =>
      if zone == .player p .deck then
        match observed.deckTop with
        | some (id, card) =>
          String.intercalate "\t" ["z", name, toString (s.zone zone).length, s!"{id.n}:{card.val}"]
        | none => zoneRow s known zone name visible
      else zoneRow s known zone name visible
    String.intercalate "\n" ([header] ++ progress ++ combat.toList ++ dice ++ rows ++ inspection ++ duelDetails s ++
      handDecisions s p actions ++ duel.log.encode ++ moves ++ fill)

end FabDriver

end
