module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.LifeGainSimulations

open Fab FabTest.CruSimulationFixtures

private def bloom := FabCards.ROS.ROS_005_Y
private def heartbeat := FabCards.ROS.ROS_016_B
private def rune := FabCards.ARC.runechantToken

private def position : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨[bloom, heartbeat, rune]⟩, phase := .actionPhase
      active := some payer, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((start.setLife payer 20).setLife opponent 20).setPool payer { resources := 2, actionPoints := 2 }

private def play (start : GameState) (card : CardDef) (mode : MeldMode) : Option GameState := do
  let (ready, id) ← placeInHand start payer card
  let passes := if mode == .both then passBoth ++ passBoth else passBoth
  runActions ready (⟨.player payer, .playCard id false mode⟩ :: passes)

private def resolvedWithLifeHistory (mode : MeldMode) : Option (Int × Nat) := do
  let gained ← play position heartbeat .left
  let source : ObjId := ⟨gained.nextId⟩
  let lost := (execPrim gained payer source [] (.loseLife .controller (.const 2))).1
  let resolved ← play lost bloom mode
  return (resolved.lifeOf payer, (resolved.zone (.player payer .permanent)).length)

#guard resolvedWithLifeHistory .left == some (21, 3)
#guard resolvedWithLifeHistory .right == some (22, 0)
#guard resolvedWithLifeHistory .both == some (22, 4)

private def beginsWithoutGains : Option Bool := do
  let gained ← play position heartbeat .left
  let (cleaned, _) ← microStep { gained with pending := [.endTurnCleanup payer] }
  return gained.lifeGainsThisTurn == [(payer, 1), (payer, 1), (payer, 1)] &&
    cleaned.lifeGainsThisTurn.isEmpty

#guard beginsWithoutGains == some true

private def preventedGain : Option Bool := do
  let restriction : ContinuousEffect :=
    { id := 0, source := ⟨0⟩, controller := opponent, target := .player payer
      op := .cantGainLife, duration := .thisActionPhase, timestamp := ⟨0⟩ }
  let blocked := { position with activeEffects := [restriction] }
  let resolved ← play blocked bloom .both
  return resolved.lifeOf payer == 20 && resolved.lifeGainsThisTurn.isEmpty &&
    (resolved.zone (.player payer .permanent)).isEmpty

#guard preventedGain == some true

end FabTest.LifeGainSimulations
