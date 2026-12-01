module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.MysticChakraSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def strike (name : String) (tags : List Supertype) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, supertypes := tags, types := [.action], subtypes := [.attack],
      power := some 3, defense := some 2, cost := some { actionPoints := 1 },
      keywords := [.goAgain] } }

private def board (cards : List CardDef) (transcended : Bool) : GameState :=
  let start : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 6,
    turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0],
    transcendedThisTurn := if transcended then [payer] else [] }
  ((start.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 3, resources := 5 }

private def cast (s : GameState) (id : ObjId) := runActions s (⟨.player payer, .playCard id⟩ :: passBoth)

private def tide (card : CardDef) (amount : Nat) (transcended : Bool)
    (tags : List Supertype) (valid : Bool) : Option Bool := do
  let attack := strike "Tide test attack" tags
  let (s, id) ← placeInHand (board [card, attack] transcended) payer attack
  let (s, reaction) ← placeInHand s payer card
  let attacked ← cast s id
  let defending ← runActions attacked passBoth
  let response ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let resolved ← if valid then cast response reaction else some response
  let link ← resolved.combat.bind CombatChain.activeLink?
  return (legalActions response).contains ⟨.player payer, .playCard reaction⟩ == valid &&
    linkAttackPower resolved link == 3 + (if valid then amount + (if transcended then 2 else 0) else 0)

#guard [(MST.MST_011_R, 3), (MST.MST_012_Y, 2), (MST.MST_013_B, 1)].all fun (card, n) =>
  tide card n false [.class_ .assassin] true == some true &&
    tide card n true [.talent .mystic] true == some true &&
    tide card n true [.class_ .ninja] false == some true

private def moon (card : CardDef) (amount : Nat) (transcended : Bool) : Option Bool := do
  let (s, id) ← placeInHand (board [card] transcended) payer card
  let resolved ← cast s id
  let bound := amount + (if transcended then 2 else 0)
  let first := applyDamageWithPrevention resolved payer .physical (max 1 (bound - 1))
  let second := applyDamageWithPrevention first.1 payer .arcane 3
  return first.1.lifeOf payer == 20 && second.1.lifeOf payer == 17

#guard [(MST.MST_034_R, 3), (MST.MST_035_Y, 2), (MST.MST_036_B, 1)].all fun (card, n) =>
  moon card n false == some true && moon card n true == some true

private def wind (card : CardDef) (amount : Nat) (transcended : Bool) : Option Bool := do
  let tiger := strike "Crouching Tiger" [.class_ .ninja]
  let other := strike "Wind test attack" [.class_ .ninja]
  let (s, id) ← placeInHand (board [card, tiger, other] transcended) payer card
  let (s, decoy) ← placeInHand s payer other
  let (s, target) ← placeInHand s payer tiger
  let prepared ← cast s id
  let ordinary ← cast prepared decoy
  let first ← ordinary.combat.bind CombatChain.activeLink?
  let blocking ← runActions ordinary passBoth
  let openChain ← runActions blocking (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))
  let boosted ← cast openChain target
  let second ← boosted.combat.bind CombatChain.activeLink?
  return second.linkId.n == 2 && linkAttackPower ordinary first == 3 &&
    linkAttackPower boosted second == 3 + amount + (if transcended then 2 else 0)

#guard [(MST.MST_054_R, 3), (MST.MST_055_Y, 2), (MST.MST_056_B, 1)].all fun (card, n) =>
  wind card n false == some true && wind card n true == some true

end FabTest.MysticChakraSimulations
