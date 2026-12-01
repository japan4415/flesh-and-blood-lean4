module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.ConditionalAttackKeywordSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def board (card : CardDef) : GameState :=
  let start : GameState := {
    config := .ccDuel, cards := ⟨[card]⟩, active := some payer, turn := 5, phase := .actionPhase,
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((start.setLife payer 24).setLife opponent 24).setPool payer { resources := 7, actionPoints := 2 }

private def rush (card : CardDef) (gain : Bool) : Option Bool := do
  let (ready, id) ← placeInHand (board card) payer card
  let entered ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let link ← entered.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let printed := clampNonNeg (card.front.power.getD 0)
  let granted := applyChainLinkMod entered payer source []
    (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink
  let updated ← granted.combat.bind CombatChain.activeLink?
  let prevented := applyChainLinkMod granted payer source []
    (.obj .currentAttack) .cantGainGoAgain .thisChainLink
  let disabled ← prevented.combat.bind CombatChain.activeLink?
  let defending ← runActions (if gain then granted else prevented) passBoth
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let [trigger] ← some hit.pendingTriggers | none
  let settled ← runActions hit ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  return linkAttackPower entered link == printed &&
    linkAttackPower granted updated == printed + 1 &&
    linkAttackPower prevented disabled == printed &&
    hit.lifeOf opponent == 24 - Int.ofNat (printed + if gain then 1 else 0) &&
    settled.lifeOf opponent == hit.lifeOf opponent - 1

#guard [OMN.OMN_068_R, OMN.OMN_069_Y, OMN.OMN_070_B].all fun card =>
  rush card false == some true && rush card true == some true

end FabTest.ConditionalAttackKeywordSimulations
