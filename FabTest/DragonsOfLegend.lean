module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.DragonsOfLegend

open Fab FabCards FabTest.CruSimulationFixtures

private def database : CardDB := ⟨UPR.uprCards⟩
private def placeholder := UPR.UPR_225

private def cannotPlayPlaceholder : Option Bool := do
  let initial : GameState := {
    config := .ccDuel, cards := database, active := some payer, turn := 1,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let state := (initial.setLife payer 30).setPool payer { actionPoints := 1, resources := 10 }
  let (state, card) ← placeInHand state payer placeholder
  return !canPlayCard state payer card

#guard (database.find? placeholder.id).any (fun card => card.wfBool && !card.isDeckCard)
#guard !(decide (CardAllowedForHero database UPR.UPR_001 placeholder.id))
#guard cannotPlayPlaceholder == some true

end FabTest.DragonsOfLegend
