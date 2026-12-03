module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.MistveilSpectralAuras

open Fab FabCards FabTest.CruSimulationFixtures

private def damageCard (name : String) (color : ColorStrip) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], color := some color } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨MON.MON_104 :: cards⟩, active := some payer, turn := 6
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 60).setLife opponent 60).setPool payer { actionPoints := 4, resources := 8 }

private def addExistingShield (s : GameState) (withShield : Bool) : GameState :=
  if withShield then createTokens s payer MON.MON_104.id 1 else s

private def cast (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (⟨.player payer, .playCard id⟩ :: passBoth)

private def depart (s : GameState) (id : ObjId) : Option GameState :=
  let destroy := Frame.run payer id false [] [.prim (.destroy .self_)]
  (advance 64 { s with pending := [destroy, .flushTriggers, .priority payer 0] } []).toOption.map Prod.fst

private def manifestations (card : CardDef) (count : Nat) (withShield : Bool) : Option Bool := do
  let s := addExistingShield (board [card]) withShield
  let finish ← cast s card
  let shield ← (finish.zone (.player payer .permanent)).head?
  return card.front.wfBool && controlledPermanentCount finish payer MON.MON_104.id == (if withShield then 2 else 1) &&
    (finish.obj? shield).any (fun token => token.plusPowerCounters == if withShield then 0 else count)

#guard [(MST.MST_152_R, 3), (MST.MST_153_Y, 2), (MST.MST_154_B, 1)].all fun (card, count) =>
  [false, true].all fun existing => manifestations card count existing == some true

private def haunting (card : CardDef) (withShield : Bool) : Option Bool := do
  let (s, aura) ← placeCard (addExistingShield (board [card]) withShield) payer .permanent card
  let departed ← depart s aura
  let finish ← resolveSingleTrigger departed
  let shield ← (finish.zone (.player payer .permanent)).head?
  return card.front.wfBool && controlledPermanentCount finish payer MON.MON_104.id == (if withShield then 2 else 1) &&
    (finish.obj? shield).any (fun token => token.plusPowerCounters == if withShield then 0 else 1)

#guard [MST.MST_140_R, MST.MST_141_Y, MST.MST_142_B].all fun card =>
  [false, true].all fun existing => haunting card existing == some true

private def essence (card : CardDef) (color : ColorStrip) (withShield : Bool) : Option Bool := do
  let wrongColor := if color == .red then .blue else .red
  let matching := damageCard "Fixture matching damage" color
  let other := damageCard "Fixture different damage" wrongColor
  let (s, matchingId) ← placeCard (board [card, matching, other]) opponent .permanent matching
  let (s, otherId) ← placeCard s opponent .permanent other
  let (s, aura) ← placeCard (addExistingShield s withShield) payer .permanent card
  let departed ← depart s aura
  let finish ← resolveSingleTrigger departed
  let (afterOther, _) := applyDamageWithPrevention finish payer .arcane 3 (some (opponent, otherId))
  let (afterMatch, _) := applyDamageWithPrevention afterOther payer .arcane 30 (some (opponent, matchingId))
  let (afterLater, _) := applyDamageWithPrevention afterMatch payer .arcane 4 (some (opponent, matchingId))
  return card.front.wfBool && finish.activeReplacements.length == (if withShield then 0 else 1) &&
    (withShield || (afterOther.lifeOf payer == 57 && afterMatch.lifeOf payer == 57 && afterLater.lifeOf payer == 53))

#guard [(MST.MST_137_R, .red), (MST.MST_138_Y, .yellow), (MST.MST_139_B, .blue)].all fun (card, color) =>
  [false, true].all fun existing => essence card color existing == some true

private def justDefending (card : CardDef) : Option Bool := do
  let (s, inHand) ← placeInHand (board [card]) payer card
  let (blocking, defender) ← moveObj s inHand .combatChain
  let settled ← depart blocking defender
  return settled.pendingTriggers.isEmpty && settled.activeReplacements.isEmpty &&
    (settled.zone (.player payer .permanent)).isEmpty

#guard [MST.MST_137_R, MST.MST_138_Y, MST.MST_139_B, MST.MST_140_R, MST.MST_141_Y, MST.MST_142_B].all
  fun card => justDefending card == some true

private def rage (withShield : Bool) : Option Bool := do
  let card := MST.MST_132_B
  let waiting ← cast (addExistingShield (board [card]) withShield) card
  let finish ← resolveSingleTrigger waiting
  let id ← (finish.zone (.player payer .permanent)).head?
  let offTurn := { finish with active := some opponent }
  return card.front.wfBool && (finish.poolOf payer).actionPoints == (if withShield then 3 else 4) &&
    (finish.characteristics id).any (fun chars => chars.keywords.contains (.ward 6) && !chars.keywords.contains (.ward 1)) &&
    (offTurn.characteristics id).any (fun chars => chars.keywords.contains (.ward 1) && !chars.keywords.contains (.ward 6))

#guard [false, true].all fun existing => rage existing == some true

end FabTest.MistveilSpectralAuras
