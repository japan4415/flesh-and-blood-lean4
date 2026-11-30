module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.BanishedOriginCostSimulations

open Fab FabTest.CruSimulationFixtures

private def runechant := FabCards.ARC.ARC_112

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, runechant]⟩, active := some payer, turn := 8,
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 22).setLife opponent 25).setPool payer { resources := 4, actionPoints := 2 }

private def enshrine (card : CardDef) (extra : Nat) (away : Bool) : Option Bool := do
  let (s, source) ← placeCard (board card) payer (if away then .banished else .hand) card
  let played ← runActions s [⟨.player payer, .playCard source⟩]
  let [layer] := played.zone .stack | none
  let settled ← runActions played passBoth
  let resources := (cardPlayCost card).resources + (if away then extra else 0)
  return (played.layerMeta.getD layer.n { controller := payer }).fromBanished == away &&
    (played.poolOf payer).resources + resources == 4 && (settled.poolOf payer).actionPoints == 2 &&
    controlledPermanentCount settled payer runechant.id == 1

#guard [(FabCards.IAR.IAR_138_R, 1), (FabCards.IAR.IAR_139_Y, 2), (FabCards.IAR.IAR_140_B, 3)].all
  fun (card, extra) => [false, true].all fun away => enshrine card extra away == some true

end FabTest.BanishedOriginCostSimulations
