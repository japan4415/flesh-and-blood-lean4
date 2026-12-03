module

import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.HeavyHittersAttackConditions

open Fab FabCards FabTest.CruSimulationFixtures

private def equipment : CardDef :=
  { id := ⟨"Head fixture"⟩, front := { name := "Head fixture", types := [.equipment], subtypes := [.head] } }

private def attack (isWarrior : Bool) : CardDef :=
  let name := if isWarrior then "Warrior attack fixture" else "Other attack fixture"
  { id := ⟨name⟩
    front := {
      name, supertypes := if isWarrior then [.class_ .warrior] else [.generic],
      types := [.action], subtypes := [.attack], cost := some { actionPoints := 1 },
      power := some 4, defense := some 2 } }

private def nonAttack : CardDef :=
  { id := ⟨"Non-attack fixture"⟩
    front := {
      name := "Non-attack fixture", types := [.action], cost := some { actionPoints := 1 }, defense := some 2 } }

private def board (card : CardDef) (resources : Nat := 6) : GameState :=
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[card, equipment, attack true, attack false, nonAttack,
      HVY.HVY_240, TCC.TCC_105, TCC.TCC_107]⟩,
    active := some payer, turn := 3, turnOrder := [payer, opponent],
    phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 25).setLife opponent 30).setPool payer { actionPoints := 6, resources }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩
private def defend (action : ActionKind) : Action := ⟨.player opponent, action⟩

private def primed (vigor might : Bool) : Option Bool := do
  let card := HVY.HVY_058_R
  let initial := board card (if vigor then 4 else 5)
  let previous := (if vigor then [(payer, TCC.TCC_107.id)] else []) ++
    (if might then [(payer, TCC.TCC_105.id)] else [])
  let (ready, id) ← placeInHand { initial with tokensControlledThisTurn := previous } payer card
  let attacking ← runActions ready (play id :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return card.wfBool && cardStaticResourceAdjustment ready payer card == (if vigor then -1 else 0) &&
    linkAttackPower attacking link == (if might then 10 else 9) &&
    (attacking.poolOf payer).resources == 0

#guard [false, true].all fun vigor => [false, true].all fun might => primed vigor might == some true

private def underdog (card : CardDef) (life equip token hit : Bool) : Option Bool := do
  let original := board card
  let original := if life then original else original.setLife payer 30
  let ready ← if equip then (placeCard original opponent .head equipment).map Prod.fst else some original
  let ready := if token then createTokens ready opponent TCC.TCC_105.id 1 else ready
  let (ready, id) ← placeInHand ready payer card
  let started ← runActions ready (play id :: passBoth)
  let buffed ← resolveSingleTrigger started
  let link ← buffed.combat.bind CombatChain.activeLink?
  let qualifies := life && equip && token
  let result ← if !hit then some buffed else do
    let dealing ← runActions buffed (passBoth ++ [defend .defendDone] ++ passBoth ++ passBoth)
    if qualifies then resolveSingleTrigger dealing else some dealing
  return card.wfBool &&
    linkAttackPower buffed link == (card.front.power.getD 0).toNat + (if qualifies then 3 else 0) &&
    linkHasKeyword buffed link .overpower == qualifies &&
    [HVY.HVY_240.id, TCC.TCC_105.id, TCC.TCC_107.id].all (fun tokenId =>
      controlledPermanentCount result payer tokenId == (if qualifies && hit then 1 else 0))

#guard [HVY.HVY_213_R, HVY.HVY_214_Y, HVY.HVY_215_B].all fun card =>
  underdog card true true true true == some true && underdog card false true true false == some true &&
  underdog card true false true false == some true && underdog card true true false false == some true

private def commanding (warrior actionDefender : Bool) : Option Bool := do
  let card := HVY.HVY_104_R
  let (ready, spell) ← placeInHand (board card) payer card
  let (ready, source) ← placeInHand ready payer (attack warrior)
  let (ready, blockedBy) ← placeInHand ready opponent (if actionDefender then attack false else nonAttack)
  let (ready, arsenal) ← placeCard ready opponent .arsenal nonAttack
  let prepared ← runActions ready (play spell :: passBoth)
  let battle ← runActions prepared (play source :: (passBoth ++ passBoth))
  let link ← battle.combat.bind CombatChain.activeLink?
  let defended ← runActions battle [defend (.defendCard blockedBy), defend .defendDone]
  let shouldDestroy := warrior && actionDefender
  let settled ← if shouldDestroy then resolveSingleTrigger defended else some defended
  return card.wfBool && linkAttackPower battle link == (if warrior then 7 else 4) &&
    (settled.locate arsenal).isNone == shouldDestroy

#guard [false, true].all fun warrior =>
  [false, true].all fun actionDefender => commanding warrior actionDefender == some true

end FabTest.HeavyHittersAttackConditions
