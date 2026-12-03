module

import FabCards.MPA
import FabCards.MST
import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabCards.MST
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.PrivateObservationSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def instant : CardDef := {
  id := ⟨"private-observation-fixture-instant"⟩
  front := { name := "Fixture instant", types := [.instant] }
}

private def equipment : CardDef := {
  id := ⟨"private-observation-fixture-equipment"⟩
  front := { name := "Fixture equipment", types := [.equipment], subtypes := [.head] }
}

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, instant, equipment]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 4, resources := 12 }

private def choose (player : PlayerId) (id : Option ObjId) : Action :=
  ⟨.player player, .pickShuffleCard id⟩

private def printedTrigger (card : CardDef) : Option Prim := do
  let [.triggered _ _ _ _ effect] := card.front.abilities | none
  let .prim body := effect.body | none
  some body

private def top (card : CardDef) : Option Bool := do
  let (s, first) ← placeCard (board card) payer .deck instant
  let (s, second) ← placeCard s payer .deck instant
  let body ← printedTrigger card
  let (unchanged, events, frames) := execPrim s payer ⟨0⟩ [] body
  let [.chooseShuffleCards chooser 0 [] [] false (some look)] := frames | none
  let active := { unchanged with pending := frames ++ unchanged.pending }
  let acknowledged ← runActions active [choose payer none]
  return chooser == payer && look.viewedCards == some [second] && events.isEmpty &&
    (acknowledged.zone (.player payer .deck)) == [second, first] &&
    (runActions active [choose opponent none]).isNone

#guard [SEA.SEA_180, SEA.SEA_241_R, SEA.SEA_242_Y, SEA.SEA_243_B].all fun card =>
  top card == some true

private def inspectEquipment (card : CardDef) : Option Bool := do
  let (s, hidden) ← placeCard (board card) opponent .head equipment
  let (s, visible) ← placeCard s opponent .chest equipment
  let s := updateSingleObject s hidden (fun obj => { obj with faceDown := true })
  let body ← printedTrigger card
  let (unchanged, events, frames) := execPrim
    { s with combat := none } payer ⟨0⟩ [] (match body with
      | .lookAtPrivateEquipmentOrArsenal .defendingHero => .lookAtPrivateEquipmentOrArsenal (.seated opponent)
      | other => other)
  let [.chooseShuffleCards chooser 1 [option] [] false (some look)] := frames | none
  let selecting := { unchanged with pending := frames ++ unchanged.pending }
  let acknowledged ← runActions selecting [choose payer (some hidden), choose payer none]
  let .chooseShuffleCards reader 0 [] [] false (some inspected) :: _ := acknowledged.pending | none
  let final ← runActions acknowledged [choose payer none]
  return chooser == payer && option == hidden && option != visible && look.viewedCards == some [] &&
    events.isEmpty && reader == payer && inspected.viewedCards == some [hidden] &&
    (final.obj? hidden).any (·.faceDown) && final.zone (.player opponent .head) == [hidden] && final.zone (.player opponent .chest) == [visible]

#guard [MST.MST_206_R, MST.MST_207_Y, MST.MST_208_B].all fun card =>
  inspectEquipment card == some true

private def remember : Option Bool := do
  let card := MPA.MPA_026_B
  let (s, id) ← placeInHand (board card) opponent instant
  let (s, other) ← placeInHand s opponent instant
  let (unchanged, events, frames) :=
    execPrim s payer ⟨0⟩ [] (.inspectAndBanishFromHand (.seated opponent))
  let [.chooseShuffleCards chooser 1 [second, first] [] false (some choice)] := frames | none
  let selecting := { unchanged with pending := frames ++ [.priority opponent 0] }
  let selected ← runActions selecting [choose payer (some first), choose payer none]
  let [banished] := selected.zone (.player opponent .banished) | none
  let canPlay := fun state => (legalActions state).contains ⟨.player opponent, .playCard banished⟩
  let otherTurn := ({ selected with turn := 5 }).finishTurnEffects
  let nextTurn := { selected with active := some opponent, turn := 5 }
  return chooser == payer && choice.viewedCards == some [second, first] && first == id && second == other &&
    events.isEmpty && banished != id && (selected.zone (.player opponent .hand)) == [other] &&
    canPlay selected && canPlay otherTurn && canPlay nextTurn && !canPlay nextTurn.finishTurnEffects

#guard remember == some true

private def rememberPlayedFrom (zone : ZoneKind) : Option Bool := do
  let card := MPA.MPA_026_B
  let (s, id) ← placeCard (board card) payer zone card
  let s := if zone == .banished then
    { s with activeEffects := [{
      id := s.nextTimestamp, source := id, controller := payer, target := .obj id
      op := .allowBanishedPlay none, duration := .thisTurn, timestamp := ⟨s.nextTimestamp⟩ }] }
  else s
  let attacking ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let effective ← (attacking.characteristics source).bind (·.power)
  let printed ← card.front.power
  return link.playedFromHand == (zone == .hand) && link.playedFromArsenal == (zone == .arsenal) &&
    link.playedFromBanished == (zone == .banished) &&
    effective == printed + (if zone == .banished then 2 else 0)

private def rememberPlacedDirectly : Option Bool := do
  let card := MPA.MPA_026_B
  let (s, id) ← placeInHand (board card) payer card
  let (s, entered) ← moveObj s id .combatChain .top false
  let attacking := { s with combat := some { step := .reaction, links := [{
    linkId := ⟨1⟩, attacker := payer, defender := opponent, attack := some entered
    attackLki := captureLki s entered payer }] } }
  let printed ← card.front.power
  let effective ← (attacking.characteristics entered).bind (·.power)
  return entered != id && effective == printed + 2

#guard [ZoneKind.hand, .arsenal, .banished].all fun zone => rememberPlayedFrom zone == some true
#guard rememberPlacedDirectly == some true

end FabTest.PrivateObservationSimulations
