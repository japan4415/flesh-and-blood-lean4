module

import FabCards.RVD
import FabTest.CruSimulationFixtures
meta import FabCards.RVD
meta import FabTest.CruSimulationFixtures

namespace FabTest.ClearingBellowSimulations

open Fab FabTest.CruSimulationFixtures

private def bellow := FabCards.RVD.RVD_025_B
private def handCard := FabCards.WTR.WTR_203_R

private def targetedIntimidation (target : PlayerId) : Option Bool := do
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[bellow, handCard]⟩, turn := 6, phase := .actionPhase,
      active := some payer, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let ready := ((s.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 1 }
  let (s, source) ← placeInHand ready payer bellow
  let (s, home) ← placeInHand s payer handCard
  let (s, away) ← placeInHand s opponent handCard
  let choosing ← runActions s [⟨.player payer, .playCard source⟩]
  let hidden ← runActions choosing (⟨.player payer, .pickHeroTarget target⟩ :: passBoth)
  let [item] := hidden.zone (.player target .banished) | none
  let unchosen := if target == payer then opponent else payer
  let unchosenCard := if target == payer then away else home
  return hidden.zone (.player target .hand) == [] && (hidden.obj? item).any (·.faceDown) &&
    hidden.zone (.player unchosen .hand) == [unchosenCard] && hidden.delayedTriggers.length == 1 &&
    (hidden.poolOf payer).actionPoints == 1

#guard targetedIntimidation payer == some true
#guard targetedIntimidation opponent == some true

end FabTest.ClearingBellowSimulations
