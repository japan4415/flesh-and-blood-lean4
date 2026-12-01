module

import FabCards.MPA
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.FirstDiseaseDestructionSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def card := MPA.MPA_032_B

private def board : GameState :=
  let base : GameState := {
    config := .ccDuel, cards := ⟨[card, OUT.OUT_234, OUT.OUT_235, OUT.OUT_236]⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((base.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 3, resources := 10 }

private def destroyDisease (s : GameState) (owner : PlayerId) (token : CardDef) : Option GameState := do
  let created := createTokens s owner token.id 1
  let target ← (created.zone (.player owner .permanent)).head?
  let (ready, _) ← (advance 64 { created with pending := [
    .run payer target false [] [.prim (.destroy (.declared target))], .flushTriggers, .priority payer 0] } []).toOption
  return ready

private def resolveOne (s : GameState) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def firstEachName : Option Bool := do
  let before ← destroyDisease board payer OUT.OUT_234
  let (ready, spell) ← placeInHand before payer card
  let installed ← runActions ready (⟨.player payer, .playCard spell⟩ :: passBoth)
  let same ← destroyDisease installed opponent OUT.OUT_234
  let eligible ← destroyDisease same opponent OUT.OUT_235
  let copied ← resolveOne eligible
  let repeated ← destroyDisease copied payer OUT.OUT_235
  let other ← destroyDisease repeated payer OUT.OUT_236
  let done ← resolveOne other
  return before.pendingTriggers.isEmpty && same.pendingTriggers.isEmpty &&
    installed.delayedTriggers.length == 1 && repeated.pendingTriggers.isEmpty &&
    done.destroyedDiseaseNamesThisTurn.length == 3 &&
    controlledPermanentCount done opponent OUT.OUT_235.id == 1 &&
    controlledPermanentCount done payer OUT.OUT_236.id == 1 &&
    controlledPermanentCount done opponent OUT.OUT_234.id == 0

#guard firstEachName == some true

private def expiry : Option Bool := do
  let (ready, spell) ← placeInHand board payer card
  let installed ← runActions ready (⟨.player payer, .playCard spell⟩ :: passBoth)
  let tomorrow := { installed with turn := installed.turn + 1 }
  let after ← destroyDisease tomorrow opponent OUT.OUT_234
  return after.pendingTriggers.isEmpty && after.destroyedDiseaseNamesThisTurn.length == 1

#guard expiry == some true

end FabTest.FirstDiseaseDestructionSimulations
