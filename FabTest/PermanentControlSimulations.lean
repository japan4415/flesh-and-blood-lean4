module

import FabCards.DTD
import FabCards.EVR
import FabCards.SUP
import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.EVR
meta import FabCards.SUP
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.PermanentControlSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def item (cost : Nat) : CardDef :=
  { id := ⟨"control-fixture-item-" ++ toString cost⟩
    front := {
      name := "Fixture item", types := [.action], subtypes := [.item]
      cost := some { resources := cost } } }

private def board (cards : List CardDef) : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [DTD.DTD_227_R, SUP.SUP_085_Y, item 1, item 3, TCC.TCC_105]⟩
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((state.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 3, resources := 10 }

private def declare (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (⟨.player payer, .playCard id⟩ :: passBoth)

private def resolveTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def acquiredItem (eligible : Bool) : Option Bool := do
  let (state, attack) ← placeInHand (board []) payer DTD.DTD_227_R
  let (state, chosen) ← placeCard state opponent .permanent (item (if eligible then 1 else 3))
  let (state, _) ← placeCard state opponent .permanent (item 3)
  let (state, _) ← placeCard state payer .deck DTD.DTD_227_R
  let attacking ← declare state attack
  let hit ← runActions attacking (passBoth ++ (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth))
  let resolved ← resolveTrigger hit
  if eligible then
    let (done, events) ← (step 64 resolved ⟨.player payer, .pickMode 0⟩).toOption
    return events.contains (.changedControl chosen opponent payer) &&
      done.locate chosen == some (.player payer .permanent) &&
      (done.obj? chosen).any (fun obj => obj.owner == opponent && obj.controller == payer) &&
      (done.zone (.player payer .hand)).isEmpty
  else
    return resolved.locate chosen == some (.player opponent .permanent) &&
      (resolved.zone (.player payer .hand)).length == 1

#guard acquiredItem true == some true
#guard acquiredItem false == some true

private def stolenAura : Option Bool := do
  let (state, attack) ← placeInHand (board []) payer SUP.SUP_085_Y
  let state := createTokens state payer TCC.TCC_105.id 2
  let state := createTokens state opponent TCC.TCC_105.id 1
  let [aura] := state.zone (.player opponent .permanent) | none
  let attacking ← declare state attack
  let before ← attacking.combat.bind CombatChain.activeLink?
  let resolved ← resolveTrigger attacking
  let (done, events) ← (step 64 resolved ⟨.player payer, .pickMode 0⟩).toOption
  let afterward ← done.combat.bind CombatChain.activeLink?
  return events.contains (.changedControl aura opponent payer) &&
    controlledPermanentCount done payer TCC.TCC_105.id == 3 &&
    linkAttackPower done afterward == linkAttackPower attacking before + 3

#guard stolenAura == some true

end FabTest.PermanentControlSimulations
