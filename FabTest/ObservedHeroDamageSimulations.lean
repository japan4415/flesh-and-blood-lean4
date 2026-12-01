module

import FabCards.ELE
import FabCards.IAR
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ELE
meta import FabCards.IAR
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.ObservedHeroDamageSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card]⟩, active := some payer, turn := 5, phase := .actionPhase
      pending := [.priority payer 0], turnOrder := [payer, opponent] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 12 }

private def damage (s : GameState) (dealer target : PlayerId) (amount : Nat) : GameState :=
  (applyDamageWithPrevention s target .physical amount (some (dealer, ⟨99⟩))).1

private def gear (card : CardDef) (zone : ZoneKind) : Option Bool := do
  let (s, id) ← placeCard (board card) payer zone card
  let action := ⟨Actor.player payer, ActionKind.activateAbility id 0⟩
  let afterLoss := s.loseLife payer 1
  let wounded := damage s opponent payer 2
  let settled ← runActions wounded (action :: passBoth)
  let afterShield := damage settled opponent payer 1
  let [destroyed] := settled.zone (.player payer .graveyard) | none
  return !(legalActions s).contains action && !(legalActions afterLoss).contains action &&
    (legalActions wounded).contains action && !afterLoss.tookDamage payer &&
    wounded.heroDamageThisTurn == [(some opponent, payer)] &&
    (settled.cardDefOf? destroyed).any (·.id == card.id) &&
    afterShield.lifeOf payer == wounded.lifeOf payer && !afterShield.tookDamage opponent

private def frenzy (card : CardDef) (historical : Bool) : Option Bool := do
  let s := board card
  let s := if historical then damage s payer opponent 1 else s.loseLife opponent 1
  let (s, id) ← placeInHand s payer card
  let attacking ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let first ← attacking.combat.bind CombatChain.activeLink?
  let defending ← runActions attacking passBoth
  let damage ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let hit ← damage.combat.bind CombatChain.activeLink?
  return linkHasKeyword attacking first .goAgain == historical &&
    hit.hit && damage.heroDamageThisTurn.contains (some payer, opponent) &&
    linkHasKeyword damage hit .goAgain

#guard gear ELE.ELE_236 .legs == some true
#guard gear ROS.ROS_212 .head == some true
#guard gear ROS.ROS_213 .chest == some true
#guard gear ROS.ROS_214 .arms == some true
#guard [IAR.IAR_123_R, IAR.IAR_124_Y, IAR.IAR_125_B].all fun card =>
  frenzy card false == some true && frenzy card true == some true

end FabTest.ObservedHeroDamageSimulations
