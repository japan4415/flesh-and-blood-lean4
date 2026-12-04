module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.DtdSpoiledSkull

open Fab FabCards FabTest.CruSimulationFixtures

private def actionCard (id name : String) : CardDef := {
  id := ⟨id⟩
  front := { name, types := [.action], cost := some { actionPoints := 1 } } }

private def first := actionCard "SkullRed" "Shared name"
private def otherPrinting := actionCard "SkullBlue" "Shared name"
private def second := actionCard "SkullTwo" "Second name"
private def third := actionCard "SkullThree" "Third name"

private def board : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[DTD.DTD_106, first, otherPrinting, second, third]⟩
    active := some payer, turn := 4, phase := .actionPhase
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((state.setLife payer 20).setLife opponent 20).setPool payer { resources := 1, actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def activateWhenThreeNames (randomIndex : Nat) : Option Bool := do
  let (state, skull) ← placeCard board payer .head DTD.DTD_106
  let (state, firstId) ← placeCard state payer .banished first
  let (state, duplicate) ← placeCard state payer .banished otherPrinting
  let (state, secondId) ← placeCard state payer .banished second
  let activate := act (.activateAbility skull 0 none)
  let wasIllegal := !(legalActions state).contains activate
  let (state, thirdId) ← placeCard state payer .banished third
  let choose (card : ObjId) := act (.pickShuffleCard (some card))
  let confirming := act (.pickShuffleCard none)
  let firstChosen ← runActions state [activate, choose firstId]
  let paid ← runActions firstChosen [choose secondId, choose thirdId, confirming]
  let chance ← runActions paid passBoth
  let some (.chanceEffect _ _ _ _ options) := chance.pending.head? | none
  let resolved ← runActions chance [⟨.chance, .pickMode randomIndex⟩]
  let requested ← [firstId, secondId, thirdId][randomIndex]?
  let canPlay := [firstId, duplicate, secondId, thirdId].filter (canPlayFromBanished resolved payer)
  return wasIllegal && !(legalActions firstChosen).contains (choose duplicate) &&
    !(legalActions firstChosen).contains confirming && options.length == 3 &&
    (paid.zone (.player payer .head)).isEmpty &&
    (paid.zone (.player payer .banished)).length == 5 &&
    (paid.poolOf payer).resources == 0 && (paid.poolOf payer).actionPoints == 0 &&
    canPlay == [requested] && (resolved.poolOf payer).actionPoints == 1

#guard [0, 1, 2].all fun index => activateWhenThreeNames index == some true

end FabTest.DtdSpoiledSkull
