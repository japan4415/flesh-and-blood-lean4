module

import FabCards.CRU
import FabTest.CruSimulationFixtures
meta import FabCards.CRU
meta import FabTest.CruSimulationFixtures

namespace FabTest.RegisteredCruSimulations

open Fab FabTest.CruSimulationFixtures

private def plain := FabCards.WTR.WTR_203_R
private def record (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨plain :: FabCards.ARC.runechantToken :: cards⟩,
      active := some payer, turn := 6, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 25).setLife opponent 30).setPool payer { resources := 12, actionPoints := 3 }

private def skullhorn : Option Bool := do
  let card := FabCards.CRU.CRU_006
  let (s, id) ← placeCard (record [card]) payer .head card
  let (s, _) ← placeCard s payer .deck plain
  let (done, events) ← (step 64 s ⟨.player payer, .activateAbility id 0⟩).toOption
  let settled ← runActions done passBoth
  return events.contains (.destroyed id) && (settled.poolOf payer).actionPoints == 3 &&
    (settled.zone (.player payer .hand)).isEmpty &&
    (settled.zone (.player payer .graveyard)).length == 2 &&
    card.front.keywords.contains (.arcaneBarrier 2)

#guard skullhorn == some true

private def copper : Option Bool := do
  let card := FabCards.CRU.CRU_197
  let s := createTokens (record [card]) payer card.id 1
  let [id] := s.zone (.player payer .permanent) | none
  let (s, _) ← placeCard s payer .deck plain
  let (done, events) ← (step 64 s ⟨.player payer, .activateAbility id 0⟩).toOption
  let settled ← runActions done passBoth
  return events.contains (.destroyed id) && (settled.poolOf payer).resources == 8 &&
    (settled.poolOf payer).actionPoints == 3 && (settled.zone (.player payer .hand)).length == 1 &&
    (settled.zone (.player payer .permanent)).isEmpty

#guard copper == some true

private def heroTarget (s : GameState) (card : CardDef) (target : PlayerId) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s ([⟨.player payer, .playCard id⟩, ⟨.player payer, .pickHeroTarget target⟩] ++ passBoth)

private def forebode (card : CardDef) (amount : Int) (target : PlayerId) : Option Bool := do
  let (s, id) ← placeCard (record [card]) payer .deck plain
  let chosen ← heroTarget s card target
  let .chooseOpt player seen _ _ _ :: _ := chosen.pending | none
  return player == payer && seen == id &&
    chosen.lifeOf payer == (if target == payer then 25 - amount else 25) &&
    chosen.lifeOf opponent == (if target == opponent then 30 - amount else 30)

#guard [(FabCards.CRU.CRU_168_R, 3), (FabCards.CRU.CRU_169_Y, 2), (FabCards.CRU.CRU_170_B, 1)].all
  fun (card, amount) => [payer, opponent].all fun target => forebode card amount target == some true

private def rouse (card : CardDef) (amount : Int) : Option Bool := do
  let nextSpell := FabCards.CRU.CRU_170_B
  let (s, _) ← placeCard (record [card, nextSpell]) payer .deck plain
  let next ← heroTarget s card opponent
  let later ← heroTarget next nextSpell opponent
  return next.lifeOf opponent == 30 - amount && later.lifeOf opponent == 28 - amount &&
    !later.activeEffects.any (fun effect => effect.op == .addToNextArcaneCard 1)

#guard [(FabCards.CRU.CRU_171_R, 4), (FabCards.CRU.CRU_172_Y, 3), (FabCards.CRU.CRU_173_B, 2)].all
  fun (card, amount) => rouse card amount == some true

private def pitchedShard : Option Bool := do
  let shard := FabCards.CRU.CRU_000_B
  let payment := { plain with
    id := ⟨"test-shard-payment"⟩
    front := { plain.front with cost := some { resources := 1, actionPoints := 1 } } }
  let state := (record [shard, payment]).setPool payer { actionPoints := 1 }
  let (s, pitchId) ← placeInHand state payer shard
  let (s, paymentId) ← placeInHand s payer payment
  let paid ← runActions s [⟨.player payer, .playCard paymentId⟩, ⟨.player payer, .pitchCard pitchId⟩]
  let trigger ← paid.pendingTriggers.head?
  let settled ← runActions paid ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  return paid.pendingTriggers.length == 1 &&
    controlledPermanentCount settled payer FabCards.ARC.runechantToken.id == 1 &&
    (settled.poolOf payer).resources == 2

#guard pitchedShard == some true

private def registerAttack (s : GameState) (action : Action) : Option GameState :=
  runActions s (action :: (passBoth ++ passBoth))

private def finishAttack (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def sledge : Option Bool := do
  let card := FabCards.CRU.CRU_024
  let (s, id) ← placeCard (record [card]) payer .weapon card
  let attack : Action := ⟨.player payer, .attackWeapon id⟩
  let first ← registerAttack s attack >>= finishAttack
  let first ← runActions first passBoth
  let second ← registerAttack first attack >>= finishAttack
  let chain ← second.combat
  return chain.links.length == 2 && chain.links.all (·.attackSource == some id) &&
    (second.poolOf payer).resources == 4 && (second.poolOf payer).actionPoints == 1 &&
    second.lifeOf opponent == 18

#guard sledge == some true

private def craterFist (crush : Bool) : Option Bool := do
  let card := FabCards.CRU.CRU_025
  let attack := { plain with
    id := ⟨"test-crater-attack"⟩
    front := { plain.front with
      cost := some { actionPoints := 1 }
      keywords := if crush then [.crush] else [] } }
  let (s, id) ← placeCard (record [card, attack]) payer .arms card
  let (s, source) ← placeInHand s payer attack
  let buffed ← runActions s (⟨.player payer, .activateAbility id 0⟩ :: passBoth)
  let attacking ← registerAttack buffed ⟨.player payer, .playCard source⟩
  let link ← attacking.combat.bind CombatChain.activeLink?
  let base := (attack.front.power.getD 0).toNat
  return (buffed.locate id).isNone && (buffed.poolOf payer).actionPoints == 3 &&
    (buffed.poolOf payer).resources == 9 && linkAttackPower attacking link == base + (if crush then 2 else 0)

#guard [true, false].all fun crush => craterFist crush == some true

private def redLiner : Option Bool := do
  let card := FabCards.CRU.CRU_121
  let arrow := FabCards.CRU.CRU_129_R
  let (s, id) ← placeCard (record [card, arrow]) payer .weapon card
  let (s, arrowId) ← placeInHand s payer arrow
  let (s, plainId) ← placeInHand s payer plain
  let activate : Action := ⟨.player payer, .activateAbility id 0⟩
  let selecting ← runActions s (activate :: passBoth)
  let pick (value : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard value⟩
  let loaded ← runActions selecting [pick (some arrowId), pick none]
  let current ← (loaded.zone (.player payer .arsenal)).head?
  let (occupied, prior) ← placeCard s payer .arsenal plain
  let unchanged ← runActions occupied (activate :: passBoth)
  return !(step 64 selecting (pick none)).isOk && !(step 64 selecting (pick (some plainId))).isOk &&
    (loaded.obj? current).any (fun obj => !obj.faceDown) &&
    (loaded.cardDefOf? current).any (·.id == arrow.id) &&
    (loaded.zone (.player payer .hand)) == [plainId] &&
    (loaded.poolOf payer).actionPoints == 3 && !(step 64 loaded activate).isOk &&
    unchanged.zone (.player payer .arsenal) == [prior]

#guard redLiner == some true

private def aetherConduit (seat : PlayerId) : Option Bool := do
  let card := FabCards.CRU.CRU_160
  let hero := FabCards.WTR.Meta.WTR_002_meta
  let (s, id) ← placeCard (record [card, hero]) payer .weapon card
  let (s, first) ← placeCard s payer .hero hero
  let (s, second) ← placeCard s opponent .hero hero
  let target := if seat == payer then first else second
  let activate : Action := ⟨.player payer, .activateAbility id 0 (some target)⟩
  let settled ← runActions s (activate :: passBoth)
  return settled.lifeOf seat == (if seat == payer then 23 else 28) &&
    (settled.poolOf payer).resources == 10 && (settled.poolOf payer).actionPoints == 2 &&
    !(step 64 settled activate).isOk

#guard [payer, opponent].all fun target => aetherConduit target == some true

end FabTest.RegisteredCruSimulations
