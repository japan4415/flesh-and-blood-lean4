module

import FabCards.PEN
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.AttackPowerThresholds

open Fab FabCards FabTest.CruSimulationFixtures

private def successor : CardDef :=
  { id := ⟨"fixture-brutality-followup"⟩
    front := { name := "Fixture followup", types := [.action], subtypes := [.attack]
               cost := some { actionPoints := 1 }, power := some 3 } }

private def arsenalCard : CardDef :=
  { id := ⟨"fixture-smashing-arsenal"⟩
    front := { name := "Fixture arsenal", types := [.action] } }

private def initial (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [successor, arsenalCard]⟩
    active := some payer, turnOrder := [payer, opponent], turn := 6, phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 6 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def attack (s : GameState) (card : CardDef) : Option (GameState × ChainLink) := do
  let (ready, held) ← placeInHand s payer card
  let opened ← runActions ready (act (.playCard held) :: passBoth ++ passBoth)
  let link ← opened.combat.bind CombatChain.activeLink?
  return (opened, link)

private def changePower (s : GameState) (delta : Int) : GameState :=
  { s with combat := s.combat.map (·.updateActiveLink (fun link => { link with powerBonus := link.powerBonus + delta })) }

private def gainsAtThreshold (card : CardDef) (goAgain : Bool) : Option Bool := do
  let (opened, _) ← attack (initial [card]) card
  let base ← card.front.power
  let below := changePower opened (5 - base)
  let equal := changePower opened (6 - base)
  let reduced := changePower equal (-1)
  let testPower (s : GameState) (power : Nat) (keyword : Bool) :=
    (s.combat.bind CombatChain.activeLink?).any (fun link =>
      linkAttackPower s link == power && linkHasKeyword s link .goAgain == keyword)
  return card.front.wfBool && testPower below 5 false && testPower reduced 5 false &&
    testPower equal (if goAgain then 6 else 9) goAgain

#guard [SUP.SUP_146_R, SUP.SUP_147_Y, SUP.SUP_148_B].all fun card =>
  gainsAtThreshold card true == some true

#guard [SUP.SUP_149_R, SUP.SUP_150_Y, SUP.SUP_151_B].all fun card =>
  gainsAtThreshold card false == some true

private def hitAtThreshold (card : CardDef) (enabled : Bool) (brutality : Bool) : Option Bool := do
  let (s, _) ← placeCard (initial [card]) opponent .arsenal arsenalCard
  let (s, next) ← placeInHand s payer successor
  let (opened, _) ← attack s card
  let base ← card.front.power
  let prepared := changePower opened ((if enabled then 6 else 5) - base)
  let damage ← runActions prepared (other .defendDone :: passBoth ++ passBoth)
  let resolved ← if enabled then resolveSingleTrigger damage else some damage
  let verified ← if brutality && enabled then
    let continued ← runActions resolved passBoth
    let nextAttack ← runActions continued (act (.playCard next) :: passBoth)
    let link ← nextAttack.combat.bind CombatChain.activeLink?
    some (link.attackLki.name == successor.front.name &&
      link.attack.any (fun id => (nextAttack.characteristics id).any (·.basePower == some 6)))
    else some ((resolved.zone (.player opponent .arsenal)).isEmpty == (enabled && !brutality))
  return card.front.wfBool && verified &&
    damage.pendingTriggers.length == (if enabled then 1 else 0) &&
    damage.lifeOf opponent == (if enabled then 34 else 35)

#guard [false, true].all fun enabled =>
  hitAtThreshold SUP.SUP_132_B enabled false == some true &&
  hitAtThreshold PEN.PEN_297_R enabled true == some true

end FabTest.AttackPowerThresholds
