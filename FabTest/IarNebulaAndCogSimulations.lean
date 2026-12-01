module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.IarNebulaAndCogSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def spell : CardDef := {
  id := ⟨"nebula-fixture-action"⟩
  front := {
    name := "Fixture action", types := [.action], keywords := [.goAgain],
    abilities := [.static_ none .self_ .playableFromBanished], cost := some { actionPoints := 1 } }
}

private def crankItem (crank : Bool) : CardDef := {
  id := ⟨"prong-fixture-item-" ++ toString crank⟩
  front := {
    name := "Fixture item", types := [.action], subtypes := [.item]
    keywords := if crank then [.crank] else [] }
}

private def table (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, turnOrder := [payer, opponent], active := some payer,
    turn := 9, phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 35).setLife opponent 35).setPool payer { actionPoints := 3, resources := 10 }

private def orderTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def nebula (fromBanishment : Bool) : Option Bool := do
  let weapon := IAR.IAR_108
  let (s, sword) ← placeCard (table [spell, weapon, ARC.ARC_112]) payer .weapon weapon
  let (s, id) ← placeCard s payer (if fromBanishment then .banished else .hand) spell
  let allowed (state : GameState) := (legalActions state).contains ⟨.player payer, .attackWeapon sword⟩
  let afterSpell ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  if !fromBanishment then return !allowed s && !allowed afterSpell else
  let defending ← runActions afterSpell (⟨.player payer, .attackWeapon sword⟩ :: passBoth ++ passBoth)
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let afterHit ← orderTrigger hit
  return !allowed s && allowed afterSpell && afterSpell.playedFromBanishmentThisTurn == [payer] &&
    (afterHit.obj? sword).any (·.tapped) && !allowed afterHit &&
    (afterHit.poolOf payer).resources == 9 &&
    controlledPermanentCount afterHit payer ARC.ARC_112.id == 1

#guard nebula false == some true
#guard nebula true == some true

private def discardProng (crank : Bool) : Option Bool := do
  let card := IAR.IAR_247_Y
  let (s, id) ← placeInHand (table [card, SEA.SEA_042]) payer card
  let (paid, events) ← (step 64 s ⟨.player payer, .activateAbility id 1⟩).toOption
  let choosing ← runActions paid passBoth
  let resolved ← runActions choosing [⟨.player payer, .pickMode (if crank then 1 else 0)⟩]
  let [cog] := resolved.zone (.player payer .permanent) | none
  return events.any (fun | .discarded p _ => p == payer | _ => false) &&
    controlledPermanentCount resolved payer SEA.SEA_042.id == 1 && (resolved.poolOf payer).resources == 9 &&
    ((resolved.obj? cog).map (·.counterCount .steam)) == some (if crank then 0 else 1) &&
    (resolved.poolOf payer).actionPoints == (if crank then 4 else 3)

#guard discardProng false == some true
#guard discardProng true == some true

private def hitWithProng (accept : Bool) : Option Bool := do
  let card := IAR.IAR_247_Y
  let (s, id) ← placeInHand (table [card, crankItem true, crankItem false]) payer card
  let (s, eligible) ← placeCard s payer .permanent (crankItem true)
  let (s, notCranked) ← placeCard s payer .permanent (crankItem false)
  let (s, rival) ← placeCard s opponent .permanent (crankItem true)
  let defending ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth ++ passBoth)
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let prompted ← orderTrigger hit
  let continuation ← runActions prompted [⟨.player payer, .pickMay accept⟩]
  let result ← if accept then runActions continuation [⟨.player payer, .pickMode 0⟩] else some continuation
  let counters (id : ObjId) := (result.obj? id).map (·.counterCount .steam)
  return counters eligible == some (if accept then 1 else 0) &&
    counters notCranked == some 0 && counters rival == some 0

#guard hitWithProng false == some true
#guard hitWithProng true == some true

end FabTest.IarNebulaAndCogSimulations
