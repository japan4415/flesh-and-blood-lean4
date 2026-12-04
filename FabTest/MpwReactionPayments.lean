module

import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.MpwReactionPayments

open Fab FabCards FabTest.CruSimulationFixtures

private def terms := MPW.MPW_034_R
private def stand := MPW.MPW_037_Y
private def sword : CardDef := {
  id := ⟨"Mpw Reaction Sword"⟩, front := {
    name := "Fixture Sword", types := [.weapon], subtypes := [.sword, .oneHanded],
    power := some 2, abilities := [WTR.weaponAttackAbility 0] } }
private def attackReaction : CardDef := {
  id := ⟨"Mpw Reaction Attack Reaction"⟩, front := {
    name := "Fixture Attack Reaction", types := [.attackReaction], cost := some {} } }
private def defenseReaction : CardDef := {
  id := ⟨"Mpw Reaction Defense Reaction"⟩, front := {
    name := "Fixture Defense Reaction", types := [.defenseReaction], defense := some 2, cost := some {} } }
private def reactionGear (speed : ActivationSpeed) (name : String) : CardDef := {
  id := ⟨name⟩, front := {
    name, types := [.equipment], subtypes := [.arms],
    abilities := [.activated speed false {} [] none false {}] } }
private def defenderGear := reactionGear .defenseReaction "Defending Reacting Equipment"
private def attackerGear := reactionGear .attackReaction "Attacking Reacting Equipment"

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[terms, stand, sword, attackReaction, defenseReaction, defenderGear, attackerGear]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 2 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def defend (a : ActionKind) : Action := ⟨.player opponent, a⟩

private def termsDraw (activation : Bool) : Option Bool := do
  let (s, card) ← placeInHand board payer terms
  let (s, blade) ← placeCard s payer .weapon sword
  let (s, _) ← placeCard s payer .deck attackReaction
  let (s, responder) ← if activation then placeCard s opponent .arms defenderGear
    else placeInHand s opponent defenseReaction
  let prepared ← runActions s (act (.playCard card) :: passBoth)
  let attacking ← runActions prepared (act (.attackWeapon blade) :: passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let reacting ← runActions attacking ([defend .defendDone] ++ passBoth ++ [act .pass])
  let action := if activation then ActionKind.activateAbility responder 0 else .playCard responder
  let pending ← runActions reacting [defend action]
  let layer ← (pending.zone .stack).head?
  let [trigger] := pending.pendingTriggers | none
  let drawn ← runActions pending ([act (.pickTriggerStart trigger.controller),
    ⟨.player trigger.controller, .pickTrigger trigger.id⟩] ++ passBoth.reverse)
  return terms.wfBool && linkAttackPower attacking link == 6 && pending.pendingTriggers.length == 1 &&
    (drawn.zone (.player payer .hand)).length == 1 && (drawn.zone .stack).contains layer

private def standDefense (activation : Bool) : Option Bool := do
  let (s, card) ← placeInHand board opponent stand
  let (s, blade) ← placeCard s payer .weapon sword
  let (s, responding) ← if activation then placeCard s payer .arms attackerGear
    else placeInHand s payer attackReaction
  let attacking ← runActions s (act (.attackWeapon blade) :: passBoth ++ passBoth)
  let reacting ← runActions attacking ([defend (.defendCard card), defend .defendDone] ++ passBoth)
  let link ← reacting.combat.bind CombatChain.activeLink?
  let id ← link.defending.head?
  let action := if activation then ActionKind.activateAbility responding 0 else .playCard responding
  let pending ← runActions reacting [act action]
  let layer ← (pending.zone .stack).head?
  let increased ← resolveSingleTrigger pending
  return stand.wfBool && cardDefenseOnLink reacting link id == 3 && pending.pendingTriggers.length == 1 &&
    cardDefenseOnLink increased link id == 5 && (increased.zone .stack).contains layer

#guard [false, true].all fun activation => termsDraw activation == some true
#guard [false, true].all fun activation => standDefense activation == some true

end FabTest.MpwReactionPayments
