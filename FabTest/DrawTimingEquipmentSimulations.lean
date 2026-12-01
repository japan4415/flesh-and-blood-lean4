module

import FabCards.HVY
import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.DrawTimingEquipmentSimulations

open Fab FabTest.CruSimulationFixtures

private def basic := FabCards.WTR.WTR_203_R

private def arena (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨basic :: cards⟩, active := some payer
      turn := 4, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { resources := 8, actionPoints := 1 }

private def mayDraw (s : GameState) (player : PlayerId) (drawn : Bool) : Option GameState := do
  if !drawn then some s else
    let (staged, _) ← placeCard s player .deck basic
    return (drawOne staged player).1

private def highRiser (drawn : Bool) : Option Bool := do
  let hammer := FabCards.HVY.HVY_049
  let (s, id) ← placeCard (arena [hammer]) payer .weapon hammer
  let ready ← mayDraw s payer drawn
  let entered ← runActions ready (⟨.player payer, .attackWeapon id⟩ :: passBoth)
  let link ← entered.combat.bind CombatChain.activeLink?
  return linkAttackPower entered link == (if drawn then 4 else 3) &&
    (entered.poolOf payer).resources == 5

#guard highRiser false == some true
#guard highRiser true == some true

private def faceAdversity (drawer : PlayerId) (drawn : Bool) : Option Bool := do
  let gear := FabCards.HVY.HVY_198
  let (s, head) ← placeCard (arena [gear]) opponent .head gear
  let (s, card) ← placeInHand s payer basic
  let ready ← mayDraw s drawer drawn
  let defending ← runActions ready (⟨.player payer, .playCard card⟩ :: (passBoth ++ passBoth))
  let move : Action := ⟨.player opponent, .defendCard head⟩
  return (legalActions defending).contains move == (drawer == payer && drawn)

#guard [payer, opponent].all fun drawer =>
  [false, true].all fun drew => faceAdversity drawer drew == some true

private def captainsCoat (drawn : Bool) : Option Bool := do
  let armor := FabCards.SEA.SEA_181
  let (s, gear) ← placeCard (arena [armor]) payer .chest armor
  let ready ← mayDraw s payer drawn
  let use : Action := ⟨.player payer, .activateAbility gear 0⟩
  if !drawn then return !(legalActions ready).contains use
  let finished ← runActions ready (use :: passBoth)
  return (finished.zone (.player payer .chest)).isEmpty &&
    (finished.poolOf payer).resources == 9 && (finished.poolOf payer).actionPoints == 1

#guard captainsCoat true == some true
#guard captainsCoat false == some true

end FabTest.DrawTimingEquipmentSimulations
