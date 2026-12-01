module

import FabCards.DTD
import FabCards.HNT
import FabCards.MON
import FabCards.MPG
import FabCards.OUT
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.HNT
meta import FabCards.MON
meta import FabCards.MPG
meta import FabCards.OUT
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.LiveCardCostSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef :=
  { id := ⟨"cost-fixture-attack"⟩, front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack],
      keywords := [.goAgain, .stealth], power := some 3, cost := some { actionPoints := 1 } } }

private def priorAttack := { attack with front := { attack.front with name := "Surging Strike" } }

private def pitched (color : ColorStrip) : CardDef :=
  { id := ⟨"cost-fixture-top"⟩, front := { name := "Fixture top", types := [.action], color := some color } }

private def board (cards : List CardDef) : GameState :=
  let start : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [attack, WTR.WTR_075, WTR.WTR_115]⟩,
    active := some payer, turn := 3, phase := .actionPhase,
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((start.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 4, resources := 12 }

private def cost (s : GameState) (card : CardDef) (banished : Bool := false) : Nat :=
  (modifiedCardPlayCost s payer card (fromBanished := banished)).resources

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def chargeTwice : Option Bool := do
  let card := MON.MON_032_Y
  let ready := board [card]
  let (inHand, _) ← placeInHand ready payer attack
  let (inHand, _) ← placeInHand inHand payer attack
  let first := (execPrim inHand payer ⟨0⟩ [] (.charge .controller)).1
  let second := (execPrim first payer ⟨0⟩ [] (.charge .controller)).1
  return second.chargedThisTurn.count payer == 2 &&
    [cost ready card, cost first card, cost second card] ==
      [(cardPlayCost card).resources, (cardPlayCost card).resources - 2, (cardPlayCost card).resources - 4]

#guard chargeTwice == some true

private def seismic : Bool :=
  let card := MPG.MPG_019_B
  let ready := board [card]
  let mine := createTokens ready payer WTR.WTR_075.id 2
  let theirs := createTokens mine opponent WTR.WTR_075.id 3
  cost theirs card == cost ready card - 2 && cost mine card == cost theirs card

#guard seismic

private def weaponCost : Option Bool := do
  let card := PEN.PEN_048_R
  let (ready, one) ← placeCard (board [card]) payer .weapon WTR.WTR_115
  let (ready, other) ← placeCard ready opponent .weapon WTR.WTR_115
  let powered := updateSingleObject (updateSingleObject ready one
    (fun o => { o with plusPowerCounters := 2 })) other (fun o => { o with plusPowerCounters := 4 })
  let (ready, reaction) ← placeInHand powered payer card
  let attack ← runActions ready (⟨.player payer, .attackWeapon one⟩ :: (passBoth ++ passBoth))
  let window ← runActions attack (⟨.player opponent, .defendDone⟩ :: passBoth)
  let more ← runActions window (play reaction :: passBoth)
  let current ← more.combat.bind CombatChain.activeLink?
  return cost powered card == (cardPlayCost card).resources - 2 &&
    linkAttackPower more current == (WTR.WTR_115.front.power.getD 0).toNat + 7

#guard weaponCost == some true

private def combo (card : CardDef) (correct : Bool) : Option Bool := do
  let earlier := if correct then priorAttack else attack
  let (ready, one) ← placeInHand (board [earlier, card]) payer earlier
  let (ready, two) ← placeInHand ready payer card
  let wait ← runActions ready (play one :: (passBoth ++ passBoth))
  let next ← runActions wait (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))
  let new ← runActions next (play two :: passBoth)
  let link ← new.combat.bind CombatChain.activeLink?
  return cost next card == cost ready card - (if correct then 1 else 0) &&
    linkAttackPower new link == (card.front.power.getD 0).toNat + (if correct then 2 else 0)

#guard [OUT.OUT_074_R, OUT.OUT_075_Y, OUT.OUT_076_B].all fun card =>
  combo card true == some true && combo card false == some true

private def stains (card : CardDef) (bonus : Nat) : Option Bool := do
  let (ready, id) ← placeInHand (board [card]) payer attack
  let (ready, reaction) ← placeInHand ready payer card
  let attacked ← runActions ready (play id :: (passBoth ++ passBoth))
  let window ← runActions attacked (⟨.player opponent, .defendDone⟩ :: passBoth)
  let marked := { window with markedPlayers := [opponent] }
  let resolved ← runActions marked (play reaction :: passBoth)
  let link ← resolved.combat.bind CombatChain.activeLink?
  return cost marked card == cost window card - 1 &&
    linkAttackPower resolved link == 3 + bonus && linkHasKeyword resolved link .goAgain

#guard [(HNT.HNT_023_R,3), (HNT.HNT_024_Y,2), (HNT.HNT_025_B,1)].all fun (card, bonus) =>
  stains card bonus == some true

private def feast (card : CardDef) (gain : Int) : Option Bool := do
  let (ready, id) ← placeCard (board [card]) payer .banished card
  let resolved ← runActions ready (play id :: passBoth)
  return resolved.lifeOf payer == 40 + gain && (ready.poolOf payer).resources - (resolved.poolOf payer).resources ==
    cost ready card true && cost ready card true == cost ready card - 2

#guard [(DTD.DTD_175_R,3), (DTD.DTD_176_Y,2), (DTD.DTD_177_B,1)].all fun (card, life) =>
  feast card life == some true

private def vile (card : CardDef) (color : ColorStrip) (expect : Bool) : Option Bool := do
  let top := pitched color
  let (ready, id) ← placeInHand (board [card, top]) payer card
  let (ready, _) ← placeCard ready opponent .deck top
  let result ← runActions ready ([play id, ⟨.player payer, .pickHeroTarget opponent⟩] ++ passBoth)
  return result.lifeOf opponent == 40 - (if expect then 1 else 0) &&
    result.lifeOf payer == 40 && (result.zone (.player opponent .deck)).isEmpty &&
    (result.zone (.player opponent .banished)).length == 1

#guard vile DTD.DTD_178_R .red true == some true
#guard vile DTD.DTD_179_Y .yellow true == some true
#guard vile DTD.DTD_180_B .blue true == some true
#guard vile DTD.DTD_178_R .blue false == some true

end FabTest.LiveCardCostSimulations
