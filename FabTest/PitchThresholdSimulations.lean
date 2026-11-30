module

import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.PitchThresholdSimulations

open Fab FabTest.CruSimulationFixtures

private def pitchCard (cost : Nat) : CardDef :=
  { id := ⟨s!"fixture-pitch-threshold-{cost}"⟩, front :=
    { name := "Fixture pitch card", types := [.action], color := some .blue, pitch := some 3,
      cost := some { resources := cost } } }

private def pitchBonus (card : CardDef) (qualified : Nat) : Option Nat := do
  let expensive := pitchCard 3
  let cheap := pitchCard 2
  let state : GameState :=
    { config := .ccDuel, active := some payer, turn := 4, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0], cards := ⟨[card, expensive, cheap]⟩ }
  let ready := ((state.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 10 }
  let (s, _) ← placeCard ready opponent .pitch expensive
  let (s, _) ← placeCard s opponent .pitch expensive
  let (s, _) ← placeCard s payer .pitch cheap
  let own ← (List.range qualified).foldlM (fun s _ => (placeCard s payer .pitch expensive).map Prod.fst) s
  let (holding, id) ← placeInHand own payer card
  let attacked ← runActions holding (⟨.player payer, .playCard id⟩ :: passBoth)
  let link ← attacked.combat.bind CombatChain.activeLink?
  return linkAttackPower attacked link

#guard [(FabCards.MPG.MPG_038_R, 6), (FabCards.MPG.MPG_039_Y, 5), (FabCards.MPG.MPG_040_B, 4)].all
  fun (card, bonus) =>
    let base := (card.front.power.getD 0).toNat
    pitchBonus card 0 == some base && pitchBonus card 1 == some base &&
      pitchBonus card 2 == some (base + bonus) && pitchBonus card 3 == some (base + bonus)

end FabTest.PitchThresholdSimulations
