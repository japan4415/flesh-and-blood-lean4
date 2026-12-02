module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrDamageRewardSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVR

private def attack : CardDef :=
  { id := ⟨"Test attack for damage rewards"⟩
    front :=
      { name := "Test attack for damage rewards", types := [.action], subtypes := [.attack]
        power := some 3, defense := some 3, cost := some { actionPoints := 1 } } }

private def revealedCard (power : Option Int) : CardDef :=
  { id := ⟨"Test revealed card for damage rewards"⟩
    front := { name := "Test revealed card for damage rewards", types := [.action], power } }

private def board (card : CardDef) (power : Option Int) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[card, attack, revealedCard power, FabCards.WTR.WTR_225]⟩,
      turn := 4, active := some payer, turnOrder := [payer, opponent],
      phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 3 }

private def damage (s : GameState) (block : Option ObjId) (card : ObjId) : Option GameState := do
  let played ← runActions s (⟨.player payer, .playCard card⟩ :: (passBoth ++ passBoth))
  let defended ← runActions played (block.toList.map fun id => ⟨.player opponent, .defendCard id⟩)
  runActions defended (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def scenario (card : CardDef) (count : Nat) (power : Option Int) (block : Bool) : Option Bool := do
  let (s, instant) ← placeInHand (board card power) payer card
  let (s, attacker) ← placeInHand s payer attack
  let (s, defender) ← placeInHand s opponent attack
  let (s, _) ← placeInHand s opponent card
  let stocked ← (List.range 3).foldlM (fun s _ => (placeCard s payer .deck (revealedCard power)).map Prod.fst) s
  let arcane := (applyDamageWithPrevention stocked opponent .arcane 2 (some (payer, attacker))).1
  let mixed := (applyDamageWithPrevention arcane opponent .generic 1 (some (payer, attacker))).1
  let ready := mixed.loseLife opponent 5
  let after ← damage ready (if block then some defender else none) attacker
  let canPlay := canPlayCard after payer instant
  if block then
    return !canPlay && !canPlayCard ready payer instant && after.damageDealtThisTurn payer == 3
  let effect ← runActions after (⟨.player payer, .playCard instant⟩ :: passBoth)
  let .chooseOpt player first others _ _ :: _ := effect.pending | none
  let picked ← runActions effect (List.replicate (count - 1) ⟨.player payer, .optPick true⟩)
  let (finished, events) ← (step 64 picked ⟨.player payer, .optPick true⟩).toOption
  let reward := power.any (fun value => decide (6 < value))
  return canPlay && !canPlayCard ready payer instant && after.damageDealtThisTurn payer == 6 &&
    after.combatDamageDealersThisTurn == [payer] && player == payer && others.length + 1 == count &&
    events.contains (.revealed payer first (revealedCard power).id) &&
    (finished.zone (.player payer .hand)).length == (if reward then 1 else 0) &&
    (finished.zone (.player payer .permanent)).length == (if reward then 1 else 0)

#guard [(EVR_173_R, 3), (EVR_174_Y, 2), (EVR_175_B, 1)].all fun (card, count) =>
  [none, some 5, some 6, some 7].all fun power => scenario card count power false == some true

#guard scenario EVR_175_B 1 (some 7) true == some true

end FabTest.EvrDamageRewardSimulations
