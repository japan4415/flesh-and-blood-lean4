module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.OmensTokenEffectSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def heroFixture : CardDef :=
  { id := ⟨"omens-test-hero"⟩
    front := { name := "Fixture Hero", types := [.hero], life := some 28, intellect := some 4 } }

private def allyFixture : CardDef :=
  { id := ⟨"omens-test-ally"⟩
    front := { name := "Fixture Ally", types := [.action], subtypes := [.ally], life := some 7 } }

private def expensive : CardDef :=
  { id := ⟨"omens-test-expensive"⟩
    front := { name := "Fixture play", types := [.action], cost := some { actionPoints := 1, resources := 3 } } }

private def board (cards : List CardDef) : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[heroFixture, allyFixture, expensive,
      OMN.OMN_203, DYN.DYN_244, ELE.ELE_110] ++ cards⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((state.setLife payer 28).setLife opponent 28).setPool payer { actionPoints := 2, resources := 8 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def resolveOne (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def pitchVoltaris : Option Bool := do
  let card := OMN.OMN_000_B
  let start := (board [card]).setPool payer { actionPoints := 1 }
  let (s, id) ← placeInHand start payer expensive
  let (s, gem) ← placeInHand s payer card
  let paid ← runActions s [play id, ⟨.player payer, .pitchCard gem⟩]
  let settled ← resolveOne paid
  return controlledPermanentCount settled payer OMN.OMN_203.id == 1 &&
    (settled.zone (.player payer .pitch)).any (fun obj => (settled.cardDefOf? obj).any (·.id == card.id)) &&
    (settled.poolOf payer).resources == 0

#guard pitchVoltaris == some true

private def nourishing : Option Bool := do
  let card := OMN.OMN_038_B
  let (s, id) ← placeInHand (board [card]) payer card
  let pending ← runActions s (play id :: passBoth)
  let settled ← resolveOne pending
  return controlledPermanentCount settled payer card.id == 1 && settled.lifeOf payer == 29

#guard nourishing == some true

private def departure : Option Bool := do
  let card := OMN.OMN_034_Y
  let (s, id) ← placeCard (board [card]) payer .permanent card
  let (waiting, _) ← (advance 64 { s with pending := [
    .run payer id false [] [.prim (.destroy (.declared id))], .flushTriggers, .priority payer 0] } []).toOption
  let settled ← resolveOne waiting
  return (settled.locate id).isNone && controlledPermanentCount settled payer ELE.ELE_110.id == 1

#guard departure == some true

private def aurora (card : CardDef) : Option Bool := do
  let (s, id) ← placeCard (board [card]) payer .hero card
  let activate : Action := ⟨.player payer, .activateAbility id 0⟩
  let ready := createTokens s payer OMN.OMN_203.id 2
  let [first, second] ← some (ready.zone (.player payer .permanent)) | none
  let paid ← runActions ready [activate, ⟨.player payer, .pickObjectTarget second⟩]
  let settled ← runActions paid passBoth
  return !(legalActions s).contains activate && (legalActions ready).contains activate &&
    (settled.obj? id).any (·.tapped) && (settled.poolOf payer).resources == 6 &&
    (settled.locate first).isSome && (settled.locate second).isNone &&
    controlledPermanentCount settled payer ELE.ELE_110.id == 1 &&
    !(legalActions settled).contains activate

#guard aurora OMN.OMN_047 == some true
#guard aurora OMN.OMN_048 == some true

private def overload (card : CardDef) (starfall targetHero : Bool) : Option Bool := do
  let start := { (board [card]) with instantsEnteredGraveyardThisTurn :=
    if starfall then [payer] else [opponent] }
  let (s, heroId) ← placeCard start opponent .hero heroFixture
  let (s, allyId) ← placeCard s opponent .permanent allyFixture
  let (s, id) ← placeInHand s payer card
  let settled ← runActions s ([play id, ⟨.player payer, .pickObjectTarget
    (if targetHero then heroId else allyId)⟩] ++ passBoth)
  return settled.lifeOf opponent == (if targetHero then 24 else 28) &&
    (livingPermanent? settled allyId).any (fun (_, life) => life == (if targetHero then 7 else 3)) &&
    controlledPermanentCount settled payer OMN.OMN_203.id == (if starfall then 1 else 0)

#guard [OMN.OMN_115_R, OMN.OMN_116_Y, OMN.OMN_117_B].all fun card =>
  overload card false true == some true && overload card true false == some true

private def thirdEye : Option Bool := do
  let card := OMN.OMN_140
  let (s, id) ← placeCard (board [card]) payer .head card
  let (s, _) ← placeCard s payer .deck expensive
  let ready := createTokens s payer DYN.DYN_244.id 1
  let [p] ← some (ready.zone (.player payer .permanent)) | none
  let paid ← runActions ready [⟨.player payer, .activateAbility id 0⟩,
    ⟨.player payer, .pickObjectTarget p⟩]
  let settled ← runActions paid passBoth
  return (settled.obj? id).any (·.tapped) && (settled.poolOf payer).resources == 7 &&
    (settled.locate p).isNone && (settled.zone (.player payer .deck)).isEmpty &&
    (settled.zone (.player payer .hand)).length == 1

#guard thirdEye == some true

private def sigil : Option Bool := do
  let card := OMN.OMN_199_B
  let (s, id) ← placeCard (board [card]) payer .permanent card
  let (waiting, _) ← (advance 64 { s with pending := [.actionPhaseStart payer] } []).toOption
  let gone ← resolveOne waiting
  let rewarded ← resolveOne gone
  return (rewarded.locate id).isNone && controlledPermanentCount rewarded payer OMN.OMN_203.id == 1

#guard sigil == some true

end FabTest.OmensTokenEffectSimulations
