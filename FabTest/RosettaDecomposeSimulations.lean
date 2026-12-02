module

import FabCards.ROS
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.RosettaDecomposeSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.ROS

private def material (name : String) (earth : Bool) (action : Bool) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := if action then [.action] else [.instant]
      supertypes := if earth then [.talent .earth] else [.generic] } }

private def earth := material "Decompose Earth instant" true false
private def earthAction := material "Decompose Earth action" true true
private def ordinaryAction := material "Decompose ordinary action" false true
private def other := material "Decompose ordinary instant" false false

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [earth, earthAction, ordinaryAction, other]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 12 }

private def choose (p : PlayerId) (id : Option ObjId) : Action := ⟨.player p, .pickShuffleCard id⟩
private def play (p : PlayerId) (id : ObjId) : Action := ⟨.player p, .playCard id⟩

private def pay (s : GameState) (p : PlayerId) (ids : List ObjId) : Option GameState :=
  runActions s ((ids.map (choose p ∘ some)) ++ [choose p none])

private def attacks (source : CardDef) (powerReward : Bool) (accept : Bool) : Option Bool := do
  let (s, spell) ← placeInHand (board [source]) payer source
  let (s, first) ← placeCard s payer .graveyard earth
  let (s, second) ← placeCard s payer .graveyard earth
  let (s, mixed) ← placeCard s payer .graveyard earthAction
  let (s, decoy) ← placeCard s payer .graveyard other
  let (s, opposing) ← placeCard s opponent .graveyard ordinaryAction
  let (s, hidden) ← placeCard s payer .graveyard earthAction
  let ready := updateSingleObject s hidden fun card => { card with faceDown := true }
  let entered ← runActions ready (play payer spell :: passBoth)
  let choosing ← resolveSingleTrigger entered
  let options := legalActions choosing
  let firstPick ← runActions choosing [choose payer (some mixed)]
  let selectable := legalActions firstPick
  let resolved ← pay choosing payer (if accept then [mixed, first, second] else [])
  let link ← resolved.combat.bind CombatChain.activeLink?
  let printed := (source.front.power.getD 0).toNat
  return options.contains (choose payer none) &&
    ([first, second, mixed].all fun id => options.contains (choose payer (some id))) &&
    ([decoy, opposing, hidden].all fun id => !(options.contains (choose payer (some id)))) &&
    !(selectable.contains (choose payer none)) && !(selectable.contains (choose payer (some mixed))) &&
    (resolved.zone (.player payer .banished)).length == (if accept then 3 else 0) &&
    linkAttackPower resolved link == printed + (if accept && powerReward then 2 else 0) &&
    resolved.lifeOf payer == (if accept && !powerReward then 31 else 30)

#guard [ROS_049_R, ROS_050_Y, ROS_051_B].all fun card =>
  [false, true].all fun accept => attacks card false accept == some true
#guard [ROS_052_R, ROS_053_Y, ROS_054_B].all fun card =>
  [false, true].all fun accept => attacks card true accept == some true

private def incomplete : Option Bool := do
  let card := ROS_052_R
  let (s, spell) ← placeInHand (board [card]) payer card
  let (s, _) ← placeCard s payer .graveyard earth
  let (s, _) ← placeCard s payer .graveyard earthAction
  let entered ← runActions s (play payer spell :: passBoth)
  let resolved ← resolveSingleTrigger entered
  let link ← resolved.combat.bind CombatChain.activeLink?
  return (resolved.zone (.player payer .banished)).isEmpty &&
    (legalActions resolved).all (fun action => action.kind != .pickShuffleCard none) &&
    linkAttackPower resolved link == (card.front.power.getD 0).toNat

#guard incomplete == some true

private def carapace (source : CardDef) (accept : Bool) : Option Bool := do
  let attack := FabCards.WTR.WTR_203_R
  let (s, strike) ← placeInHand (board [source, attack]) payer attack
  let (s, reaction) ← placeInHand s opponent source
  let (s, first) ← placeCard s opponent .graveyard earth
  let (s, second) ← placeCard s opponent .graveyard earth
  let (s, last) ← placeCard s opponent .graveyard ordinaryAction
  let defending ← runActions s (play payer strike :: passBoth ++ passBoth)
  let reacting ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ [⟨.player payer, .pass⟩])
  let choice ← runActions reacting (play opponent reaction :: passBoth.reverse)
  let resolved ← pay choice opponent (if accept then [last, first, second] else [])
  let link ← resolved.combat.bind CombatChain.activeLink?
  let printed := (source.front.defense.getD 0).toNat
  return linkTotalDefense resolved link == printed + (if accept then 1 else 0) &&
    (resolved.zone (.player opponent .banished)).length == (if accept then 3 else 0)

#guard [ROS_042_R, ROS_043_Y, ROS_044_B].all fun card =>
  [false, true].all fun accept => carapace card accept == some true

private def chorus (accept : Bool) : Option Bool := do
  let source := FabCards.PEN.PEN_213_R
  let embodiment := FabCards.ELE.ELE_109
  let runechant := FabCards.ARC.ARC_112
  let (s, spell) ← placeInHand (board [source, embodiment, runechant]) payer source
  let (s, first) ← placeCard s payer .graveyard earthAction
  let (s, second) ← placeCard s payer .graveyard earthAction
  let (s, third) ← placeCard s payer .graveyard earthAction
  let choice ← runActions s (play payer spell :: passBoth)
  let settled ← pay choice payer (if accept then [first, second, third] else [])
  return controlledPermanentCount settled payer embodiment.id == (if accept then 1 else 0) &&
    controlledPermanentCount settled payer runechant.id == 3

#guard [false, true].all fun accept => chorus accept == some true

end FabTest.RosettaDecomposeSimulations
