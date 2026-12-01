module

import FabCards.CRU
import FabCards.DTD
import FabCards.EVO
import FabCards.MPW
import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.CRU
meta import FabCards.DTD
meta import FabCards.EVO
meta import FabCards.MPW
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.CountedEquipmentAndRunesSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def deploy (label : String) (tags : List Subtype) : CardDef :=
  { id := ⟨"equipment-cost-fixture-" ++ label⟩
    front := { name := label, types := [.equipment], subtypes := tags } }

private def evoHead := deploy "evo-head" [.head, .evo]
private def evoArms := deploy "evo-arms" [.arms, .evo]
private def baseHead := deploy "base-head" [.head, .base]

private def action (isAttack boosted : Bool) : CardDef :=
  { id := ⟨"equipment-cost-attack-" ++ toString isAttack ++ "-" ++ toString boosted⟩
    front := {
      name := "Fixture action", types := [.action], supertypes := [.class_ .runeblade]
      subtypes := if isAttack then [.attack] else []
      power := some 5
      keywords := if boosted then [.boost] else [.goAgain]
      cost := some { actionPoints := 1, resources := 4 } } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [evoHead, evoArms, baseHead, ARC.runechantToken,
      action true true, action true false, action false false, DYN.Meta.DYN_111_Y_meta, EVO.Meta.EVO_234_meta,
      WTR.WTR_115]⟩,
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 5, resources := 14 }

private def cost (s : GameState) (card : CardDef) : Nat := (modifiedCardPlayCost s payer card).resources

private def mayhem (card : CardDef) : Option Bool := do
  let start := board [card]
  let (s, _) ← placeCard start payer .head baseHead
  let (s, _) ← placeCard s payer .head evoHead
  let (s, _) ← placeCard s payer .arms evoArms
  let (s, _) ← placeCard s opponent .head evoHead
  let (s, _) ← placeCard s payer .hand evoArms
  return cost s card == cost start card - 2

#guard [TCC.TCC_012_R, EVO.EVO_065_Y, TCC.TCC_023_B].all (fun card => mayhem card == some true)

private def quick (card : CardDef) (bonus : Nat) : Option Bool := do
  let start := board [card]
  let (s, _) ← placeCard start payer .permanent DYN.Meta.DYN_111_Y_meta
  let s := createTokens s payer EVO.Meta.EVO_234_meta.id 1
  let s := createTokens s opponent EVO.Meta.EVO_234_meta.id 1
  let play : Option Effect := card.front.playEffect.map (·.body)
  let pending ← match play with
    | some (.grant scope mod duration) => some (applyChainLinkMod s payer ⟨0⟩ [] scope mod duration)
    | _ => none
  let announced (state : GameState) (card : CardDef) := addObject state .stack {
    kind := .card ⟨state.nextId⟩ card.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let (pending, ordinary) ← announced pending (action true false)
  let (pending, real) ← announced pending (action true true)
  let info : LayerInfo := { controller := payer }
  let (ordinary, _) := consumeNextAttackEffects pending ordinary info
  let (boosted, remaining) := consumeNextAttackEffects pending real
    { info with boostBanishedForPlay := [(action true false).front] }
  return cost s card == cost start card - 2 && ordinary.attackPowerBonus == 0 &&
    boosted.attackPowerBonus == Int.ofNat bonus && remaining.length + 1 == pending.activeEffects.length

#guard [(EVO.EVO_225_R,4), (EVO.EVO_226_Y,3), (EVO.EVO_227_B,2)].all
  (fun (card, power) => quick card power == some true)

private def runes (skeleta : Bool) : Option Bool := do
  let template := action true false
  let setup := board [CRU.CRU_141, DTD.DTD_212_R]
  let (s, id) ← if skeleta then placeCard setup payer .chest CRU.CRU_141 else placeInHand setup payer DTD.DTD_212_R
  let announced : ActionKind := if skeleta then .activateAbility id 0 else .playCard id
  let waiting ← runActions s (⟨.player payer, announced⟩ :: passBoth)
  let withRunes := createTokens waiting payer ARC.runechantToken.id 3
  let (ready, played) ← placeInHand withRunes payer (action false false)
  let finished ← runActions ready [⟨.player payer, .playCard played⟩]
  return cost waiting template == 4 && cost withRunes template == 1 &&
    cost withRunes (action false false) == (if skeleta then 1 else 4) &&
    cost finished (action false false) == 4 && cost finished template == 1

#guard runes true == some true
#guard runes false == some true

private def dawnsmith : Option Bool := do
  let card := MPW.MPW_071_B
  let (s, source) ← placeCard (board [card]) payer .permanent card
  let (s, first) ← placeCard s payer .weapon WTR.WTR_115
  let (s, second) ← placeCard s payer .weapon WTR.WTR_115
  let (s, other) ← placeCard s opponent .weapon WTR.WTR_115
  let (starting, _) ← (advance 64 { s with phase := .startPhase, pending := [.startPhaseWork payer, .actionPhaseStart payer] } []).toOption
  let [trigger] := starting.pendingTriggers | none
  let done ← runActions starting ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  return (done.locate source).isNone && (done.obj? first).any (·.plusPowerCounters == 1) &&
    (done.obj? second).any (·.plusPowerCounters == 1) && (done.obj? other).any (·.plusPowerCounters == 0)

#guard dawnsmith == some true

end FabTest.CountedEquipmentAndRunesSimulations
