module

import FabCards.DYN
import FabCards.OMN
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabCards.OMN
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.TemporaryDefensiveAuraSimulations

open Fab FabTest.CruSimulationFixtures

private def plain := FabCards.WTR.WTR_203_R

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, plain]⟩, turn := 5, phase := .actionPhase,
      active := some payer, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 26).setLife opponent 26).setPool payer { resources := 5, actionPoints := 1 }

private def resolveTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def startAction (s : GameState) : Option GameState := do
  let waiting := { s with pending := [.actionPhaseStart payer] }
  let (choosing, _) ← (advance 64 waiting []).toOption
  resolveTrigger choosing

private def haven (card : CardDef) (protection : Nat) : Option Bool := do
  let (s, id) ← placeInHand (board card) payer card
  let entered ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let shielded ← resolveTrigger entered
  let physical := (applyDamageWithPrevention shielded payer .physical 2).1
  let arcane := (applyDamageWithPrevention physical payer .arcane (protection + 1)).1
  let expired ← startAction arcane
  return physical.lifeOf payer == 24 && arcane.lifeOf payer == 23 &&
    controlledPermanentCount shielded payer card.id == 1 && controlledPermanentCount expired payer card.id == 0

#guard [(FabCards.OMN.OMN_137_R, 3), (FabCards.OMN.OMN_138_Y, 2), (FabCards.OMN.OMN_139_B, 1)].all
  fun (card, protection) => haven card protection == some true

private def retort (card : CardDef) (barrier : Nat) : Option Bool := do
  let (s, id) ← placeInHand (board card) payer card
  let (s, hit) ← placeInHand s payer plain
  let entered ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let offered := (arcaneBarrierEffects entered payer).any (fun replacement =>
    replacement.action == .arcaneBarrierPrevent barrier)
  let started ← startAction entered
  let opened ← runActions started (⟨.player payer, .playCard hit⟩ :: passBoth)
  let link ← opened.combat.bind CombatChain.activeLink?
  return offered && (arcaneBarrierEffects started payer).isEmpty &&
    controlledPermanentCount started payer card.id == 0 && linkHasKeyword opened link .goAgain

#guard [(FabCards.OMN.OMN_196_R, 3), (FabCards.OMN.OMN_197_Y, 2), (FabCards.OMN.OMN_198_B, 1)].all
  fun (card, barrier) => retort card barrier == some true


private def patience (card : CardDef) (recipient : PlayerId) (amount : Int) : Option Bool := do
  let (s, source) ← placeCard (board card) payer .permanent card
  let next := { s with phase := .startPhase, pending := [.startPhaseWork payer, .actionPhaseStart payer] }
  let (waiting, _) ← (advance 64 next []).toOption
  let [trigger] := waiting.pendingTriggers | none
  let resolved ← runActions waiting [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id (some recipient)⟩]
  return resolved.lifeOf recipient == 26 + amount && (resolved.locate source).isNone &&
    resolved.lifeOf (if recipient == payer then opponent else payer) == 26

#guard [(FabCards.DYN.DYN_033_R, 3), (FabCards.DYN.DYN_034_Y, 2), (FabCards.DYN.DYN_035_B, 1)].all
  fun (card, amount) => patience card payer amount == some true && patience card opponent amount == some true

private def yieldPower (card : CardDef) (amount : Int) : Option Bool := do
  let (s, id) ← placeInHand (board card) payer card
  let (s, attack) ← placeInHand s payer plain
  let entered ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let started ← startAction entered
  let opened ← runActions started (⟨.player payer, .playCard attack⟩ :: passBoth)
  let link ← opened.combat.bind CombatChain.activeLink?
  return (entered.poolOf payer).actionPoints == 1 &&
    controlledPermanentCount started payer card.id == 0 &&
    linkAttackPower opened link == plain.front.power.getD 0 + amount

#guard [(FabCards.ROS.ROS_064_R, 3), (FabCards.ROS.ROS_065_Y, 2), (FabCards.ROS.ROS_066_B, 1)].all
  fun (card, amount) => yieldPower card amount == some true


end FabTest.TemporaryDefensiveAuraSimulations
