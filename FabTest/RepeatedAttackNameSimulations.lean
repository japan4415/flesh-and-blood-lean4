module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.RepeatedAttackNameSimulations

open Fab FabTest.CruSimulationFixtures

private def trap := FabCards.IAR.IAR_248_B
private def attack := FabCards.WTR.WTR_203_R

private def board (pastNames : List (PlayerId × String)) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[trap, attack]⟩, active := some payer,
      turn := 9, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0],
      cardNamesPlayedThisTurn := pastNames }
  ((s.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 2 }

private def repeatTrap (pastNames : List (PlayerId × String)) (willTrigger : Bool) : Option Bool := do
  let (s, source) ← placeInHand (board pastNames) payer attack
  let (s, discarded) ← placeInHand s payer attack
  let (s, hidden) ← placeCard s opponent .arsenal trap
  let s := updateSingleObject s hidden (fun obj => { obj with faceDown := true })
  let attacking ← runActions s (⟨.player payer, .playCard source⟩ :: (passBoth ++ passBoth))
  let settled ← runActions attacking [⟨.player opponent, .defendCard hidden⟩,
    ⟨.player opponent, .defendDone⟩]
  if !willTrigger then
    return settled.pendingTriggers.isEmpty && settled.locate discarded == some (.player payer .hand)
  else
    let [trigger] := settled.pendingTriggers | none
    let finished ← runActions settled ([⟨.player payer, .pickTriggerStart opponent⟩,
      ⟨.player opponent, .pickTrigger trigger.id⟩] ++ passBoth)
    return (finished.zone (.player payer .hand)).isEmpty &&
      (finished.zone (.player payer .graveyard)).length == 1 &&
      (finished.combat.bind CombatChain.activeLink?).any (fun link => link.defending.length == 1)

#guard repeatTrap [] false == some true
#guard repeatTrap [(opponent, "A Different Name")] false == some true
#guard repeatTrap [(opponent, attack.front.name)] true == some true
#guard repeatTrap [(payer, attack.front.name)] true == some true

end FabTest.RepeatedAttackNameSimulations
