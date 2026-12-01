module

import FabCards.DTD
import FabCards.ELE
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.ELE
meta import FabTest.CruSimulationFixtures

namespace FabTest.PreparedPaidAttackSimulations

open Fab FabTest.CruSimulationFixtures

private def ordinary := FabCards.WTR.WTR_203_R

private def material (talent : Option Talent) : CardDef :=
  { id := ⟨"prepared-extra-payment-material"⟩
    front := { name := "Fixture payment", types := [.action], supertypes := talent.toList.map .talent } }

private def baseAttack (talent : Option Talent) : CardDef :=
  { id := ⟨"prepared-extra-payment-attack"⟩
    front :=
      { name := "Fixture attack", types := [.action], subtypes := [.attack], power := some 2,
        cost := some { actionPoints := 1 }, supertypes := talent.toList.map .talent } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨ordinary :: cards⟩
      active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
      pending := [.priority payer 0] }
  ((s.setLife payer 28).setLife opponent 28).setPool payer { resources := 8, actionPoints := 4 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def playAttackWithCost (s : GameState) (attack material : ObjId) (pay : Bool) :
    Option GameState :=
  let hand := if pay then [Action.mk (.player payer) (.pickHandCostCard material)] else []
  runActions s ([play attack, ⟨.player payer, .pickMay pay⟩] ++ hand ++ passBoth)

private def setup (support attack material : CardDef) : Option (GameState × ObjId × ObjId × ObjId) := do
  let (s, resolving) ← placeInHand (board [support, attack, material]) payer support
  let (s, id) ← placeInHand s payer attack
  let (s, witness) ← placeInHand s payer material
  let (s, plain) ← placeInHand s payer ordinary
  let ready ← runActions s (play resolving :: passBoth)
  return (ready, id, witness, plain)

private def awaitPayment (support : CardDef) (kind : AttackCostKind) (bonus : Nat) : Option Bool := do
  let talent := if kind == .fusion then some .earth else none
  let attack := if kind == .fusion then FabCards.ELE.singleTalentFusion (baseAttack talent) .earth []
    else FabCards.MON.optionalCharge (baseAttack talent)
  let (s, id, witness, plain) ← setup support attack (material talent)
  let other ← runActions s (play plain :: passBoth)
  let skipped ← playAttackWithCost s id witness false
  let paid ← playAttackWithCost s id witness true
  let ordinaryLink ← other.combat.bind CombatChain.activeLink?
  let skippedLink ← skipped.combat.bind CombatChain.activeLink?
  let paidLink ← paid.combat.bind CombatChain.activeLink?
  let waiting (state : GameState) := state.activeEffects.any (·.target == .nextAttackWithCost kind)
  return waiting other && waiting skipped && !waiting paid && linkAttackPower other ordinaryLink == 4 &&
    linkAttackPower skipped skippedLink == 2 && linkAttackPower paid paidLink == 2 + bonus &&
    (if kind == .fusion then paidLink.fusedTalents == [.earth] else
      paidLink.chargedColor.isNone && (paid.zone (.player payer .soul)).length == 1)

#guard [(FabCards.ELE.ELE_103_R, 4), (FabCards.ELE.ELE_104_Y, 3), (FabCards.ELE.ELE_105_B, 2)].all
  fun (card, amount) => awaitPayment card .fusion amount == some true

#guard [(FabCards.DTD.DTD_072_R, 3), (FabCards.DTD.DTD_073_Y, 2), (FabCards.DTD.DTD_074_B, 1)].all
  fun (card, amount) => awaitPayment card .charge amount == some true

private def weave (card : CardDef) (kind : Talent) (power : Nat) (pay compatible : Bool) : Option Bool := do
  let root := baseAttack (if compatible then some .elemental else none)
  let attack := FabCards.ELE.singleTalentFusion root kind []
  let (s, id, proof, _) ← setup card attack (material (some kind))
  let finished ← playAttackWithCost s id proof pay
  let link ← finished.combat.bind CombatChain.activeLink?
  let conditionalBonus := if kind == .earth && pay then 1 else 0
  return linkAttackPower finished link == 2 + (if compatible then power + conditionalBonus else 0) &&
    linkHasKeyword finished link .dominate == (compatible && pay && kind == .ice) &&
    linkHasKeyword finished link .goAgain == (compatible && pay && kind == .lightning) &&
    finished.activeEffects.any (fun effect => match effect.target with | .nextAttackCard _ => true | _ => false) ==
      !compatible

#guard [(FabCards.ELE.ELE_122_R, Talent.earth, 3), (FabCards.ELE.ELE_123_Y, .earth, 2),
  (FabCards.ELE.ELE_124_B, .earth, 1), (FabCards.ELE.ELE_154_R, .ice, 3), (FabCards.ELE.ELE_155_Y, .ice, 2),
  (FabCards.ELE.ELE_156_B, .ice, 1), (FabCards.ELE.ELE_180_R, .lightning, 3),
  (FabCards.ELE.ELE_181_Y, .lightning, 2), (FabCards.ELE.ELE_182_B, .lightning, 1)].all
    fun (card, kind, amount) => [false, true].all fun pay =>
      [false, true].all fun compatible => weave card kind amount pay compatible == some true

end FabTest.PreparedPaidAttackSimulations
