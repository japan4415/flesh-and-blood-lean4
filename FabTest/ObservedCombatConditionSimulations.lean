module

import FabCards.PEN
import FabCards.SUP
import FabCards.HVY
import FabCards.MST
import FabCards.EVO
import FabCards.HNT
import FabCards.RVD
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.SUP
meta import FabCards.HVY
meta import FabCards.MST
meta import FabCards.EVO
meta import FabCards.HNT
meta import FabCards.RVD
meta import FabTest.CruSimulationFixtures

namespace FabTest.ObservedCombatConditionSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def table (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, turnOrder := [payer, opponent], active := some payer,
    turn := 9, phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 35).setLife opponent 35).setPool payer { actionPoints := 3, resources := 10 }

private def attack (s : GameState) (id : ObjId) : Option (GameState × ChainLink) := do
  let attacking ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (attacking, link)

private def execute (s : GameState) (controller : PlayerId) (effect : Prim) : GameState :=
  let (outcome, events, _) := execPrim s controller ⟨0⟩ [] effect
  queueRuleEventTriggers outcome events (before := some s)

private def powerFromObservation (card : CardDef) (effect : Prim) (bonus : Nat) : Option Bool := do
  let (s, id) ← placeInHand (table [card]) payer card
  let (attacking, link) ← attack s id
  let printed ← card.front.power
  let wrongPlayer := execute attacking opponent effect
  let rightPlayer := execute attacking payer effect
  return linkAttackPower attacking link == printed.toNat &&
    linkAttackPower wrongPlayer link == printed.toNat && linkAttackPower rightPlayer link == printed.toNat + bonus

#guard [RVD.RVD_009_R, HVY.HVY_018_Y, HVY.HVY_019_B].all fun card =>
  powerFromObservation card (.intimidate .opposingHero) 2 == some true
#guard powerFromObservation SUP.SUP_039_Y (.crowdRespond (.player .controller) .cheer) 1 == some true
#guard powerFromObservation SUP.SUP_110_R (.crowdRespond (.player .controller) .boo) 3 == some true

private def boosted : Option Bool := do
  let card := EVO.EVO_153_R
  let (s, id) ← placeInHand (table [card]) payer card
  let (attacking, link) ← attack s id
  let power ← card.front.power
  let once := { attacking with boostsThisTurn := [payer, opponent] }
  let twice := { once with boostsThisTurn := payer :: once.boostsThisTurn }
  return linkAttackPower attacking link == power.toNat && linkAttackPower once link == power.toNat &&
    linkAttackPower twice link == power.toNat + 2

#guard boosted == some true

private def washAway : Option Bool := do
  let card := MST.MST_091_B
  let (s, id) ← placeInHand (table [card]) payer card
  let (s, moved) ← moveObj s id .stack
  let right := { s with cardColorsPlayedThisTurn := [(payer, .blue, id)] }
  let same := { s with cardColorsPlayedThisTurn := [(payer, .blue, moved)] }
  let wrong := { s with cardColorsPlayedThisTurn := [(opponent, .blue, id), (payer, .yellow, id)] }
  let defense (state : GameState) := (state.characteristics moved).bind (·.defense)
  return defense s == some 3 && defense right == some 5 && defense same == some 3 && defense wrong == some 3

#guard washAway == some true

private def fealty : Option Bool := do
  let card := HNT.HNT_153_R
  let token := HNT.HNT_167
  let (s, id) ← placeInHand (table [card, token]) payer card
  let (attacking, link) ← attack s id
  let other := execute attacking opponent (.createToken .controller token.id 1)
  let created := execute attacking payer (.createToken .controller token.id 1)
  let [fealty] := created.zone (.player payer .permanent) | none
  let destroyed := execute created payer (.destroy (.declared fealty))
  return !linkHasKeyword attacking link .goAgain && !linkHasKeyword other link .goAgain &&
    linkHasKeyword created link .goAgain && linkHasKeyword destroyed link .goAgain

#guard fealty == some true

private def equipment : Option Bool := do
  let vice := PEN.PEN_018
  let greaves := PEN.PEN_096
  let token := WTR.WTR_075
  let (s, arms) ← placeCard (table [vice, greaves, token]) payer .arms vice
  let (s, legs) ← placeCard s payer .legs greaves
  let seesVice (state : GameState) := (spellvoidEffects state payer).any fun effect =>
    effect.source == arms && effect.action == .spellvoidPrevent 3
  let seesDefense (state : GameState) := (state.characteristics legs).bind (·.defense)
  let theirToken := execute s opponent (.createToken .controller token.id 1)
  let ourToken := execute s payer (.createToken .controller token.id 1)
  let theyDealt := execute s opponent (.dealDamage .arcane .opposingHero (.const 1))
  let weDealt := execute s payer (.dealDamage .arcane .opposingHero (.const 1))
  return !seesVice s && !seesVice theirToken && seesVice ourToken && seesDefense s == some 1 &&
    seesDefense theyDealt == some 1 && seesDefense weDealt == some 2

#guard equipment == some true

end FabTest.ObservedCombatConditionSimulations
