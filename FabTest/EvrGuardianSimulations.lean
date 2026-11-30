module

import FabTest.CruSimulationFixtures
import FabCards.ThroughEvr
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughEvr

namespace FabTest.EvrGuardianSimulations

open Fab FabTest.CruSimulationFixtures

-- EVR030–EVR032 create their exact number of tokens and those tokens trigger
-- together on the next action phase of their controller.
private def seismicStir (id : CardId) (count : Nat) : Option Bool := do
  let card ← FabCards.throughEvrDB.find? id
  let token ← FabCards.throughEvrDB.find? ⟨"WTR_075"⟩
  let board : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[card, token]⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let start := ((board.setLife payer 30).setLife opponent 30).setPool payer { resources := 2, actionPoints := 1 }
  let (ready, source) ← placeInHand start payer card
  let paid ← runActions ready [⟨.player payer, .playCard source⟩]
  let resolved ← runActions paid passBoth
  let own := Zone.player payer .permanent
  let tokens := resolved.zone own
  let (next, _) ← (advance 96 { resolved with
    turn := 5, pools := ∅, pending := [.actionPhaseStart payer] } []).toOption
  let stacked ← runActions next (⟨.player payer, .pickTriggerStart payer⟩ ::
    next.pendingTriggers.map (fun t => ⟨.player payer, .pickTrigger t.id⟩))
  let completed ← runActions stacked ((List.replicate count passBoth).flatten)
  return (paid.zone own).isEmpty && (paid.poolOf payer).actionPoints == 0 &&
    (resolved.poolOf payer).actionPoints == 1 && (resolved.poolOf payer).totalEnergy == 0 &&
    tokens.length == count && tokens.all (fun o => (resolved.cardDefOf? o).any (·.id == token.id)) &&
    next.pendingTriggers.length == count && (completed.zone own).isEmpty &&
    completed.activeEffects.length == count && completed.activeEffects.all (fun e => e.op == .subCostRes 1)

#guard [(⟨"EVR_030_R"⟩, 3), (⟨"EVR_031_Y"⟩, 2), (⟨"EVR_032_B"⟩, 1)].all
  fun (id, count) => seismicStir id count == some true

end FabTest.EvrGuardianSimulations
