module

import FabCards.PEN
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.PitchAndDaggerConditionSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def strike (power : Int) : CardDef := {
  id := ⟨"pitch-and-dagger-fixture-" ++ toString power⟩
  front := {
    name := "Fixture attack", types := [.action], subtypes := [.attack], power := some power
    pitch := some 2, cost := some { actionPoints := 1 } }
}

private def table (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, turnOrder := [payer, opponent], active := some payer,
    turn := 9, phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 35).setLife opponent 35).setPool payer { actionPoints := 3, resources := 10 }

private def play (card : ObjId) : Action := ⟨.player payer, .playCard card⟩

private def pitchedLater (card : CardDef) (goAgain : Bool) : Option Bool := do
  let (s, id) ← placeInHand (table [card, strike 6, strike 5]) payer card
  let (s, strong) ← placeInHand s payer (strike 6)
  let (s, weak) ← placeInHand s payer (strike 5)
  let (s, _) ← placeCard s opponent .pitch (strike 6)
  let attacking ← runActions s (play id :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let (weakOnly, _) ← moveObj attacking weak (.player payer .pitch)
  let (qualified, pitchCard) ← moveObj weakOnly strong (.player payer .pitch)
  let (emptyAgain, _) ← moveObj qualified pitchCard (.player payer .deck)
  let printed ← card.front.power
  if goAgain then
    return !linkHasKeyword attacking link .goAgain && !linkHasKeyword weakOnly link .goAgain &&
      linkHasKeyword qualified link .goAgain && !linkHasKeyword emptyAgain link .goAgain
  else
    return linkAttackPower attacking link == printed.toNat && linkAttackPower weakOnly link == printed.toNat &&
      linkAttackPower qualified link == printed.toNat + 1 && linkAttackPower emptyAgain link == printed.toNat

#guard [SUP.SUP_143_R, SUP.SUP_144_Y, SUP.SUP_145_B].all fun card => pitchedLater card true == some true
#guard [SUP.SUP_158_R, SUP.SUP_159_Y, SUP.SUP_160_B].all fun card => pitchedLater card false == some true

private def equipment : Option Bool := do
  let cards := [SUP.SUP_125, SUP.SUP_126, TCC.TCC_107, strike 5, strike 6]
  let (s, arms) ← placeCard (table cards) payer .arms SUP.SUP_125
  let (s, chest) ← placeCard s payer .chest SUP.SUP_126
  let (s, attacker) ← placeInHand s payer (strike 5)
  let (s, strong) ← placeInHand s payer (strike 6)
  let (s, _) ← placeCard s payer .pitch (strike 5)
  let (s, _) ← placeCard s opponent .pitch (strike 6)
  let activate (id : ObjId) : Action := ⟨.player payer, .activateAbility id 0⟩
  let (ready, _) ← moveObj s strong (.player payer .pitch)
  let afterArms ← runActions ready (activate arms :: passBoth)
  let afterChest ← runActions afterArms (activate chest :: passBoth)
  let active ← runActions afterChest (play attacker :: passBoth)
  let link ← active.combat.bind CombatChain.activeLink?
  return !(legalActions s).contains (activate arms) && !(legalActions s).contains (activate chest) &&
    (afterArms.obj? arms).any (·.tapped) && !(legalActions afterArms).contains (activate arms) &&
    afterChest.locate chest == none && (afterChest.poolOf payer).resources == 6 &&
    (afterChest.poolOf payer).actionPoints == 3 &&
    controlledPermanentCount afterChest payer TCC.TCC_107.id == 3 && linkAttackPower active link == 6

#guard equipment == some true

private def knifeThrough (card : CardDef) (flicked owned : Bool) : Option Bool := do
  let (s, id) ← placeInHand (table [card, strike 5]) payer card
  let (s, previous) ← placeCard s payer .weapon (strike 5)
  let holder := if owned then payer else opponent
  let link : ChainLink := {
    linkId := ⟨1⟩, attacker := holder, defender := opponent, attackLki := captureLki s previous payer
    hit := !flicked, hitWeaponSubtypes := if flicked then [] else [.dagger]
    flickedDaggerHits := if flicked then [previous] else [] }
  let chain := { s with
    combat := some { step := .resolution, links := [link] }
    pending := [.priority payer 0, .combatStep .close previous] }
  let active ← runActions chain (play id :: passBoth)
  let current ← active.combat.bind CombatChain.activeLink?
  return linkHasKeyword active current .stealth && linkHasKeyword active current .goAgain == owned

#guard [PEN.PEN_147_R, PEN.PEN_148_Y, PEN.PEN_149_B].all fun card =>
  [true, false].all fun flicked => [true, false].all fun owned => knifeThrough card flicked owned == some true

end FabTest.PitchAndDaggerConditionSimulations
