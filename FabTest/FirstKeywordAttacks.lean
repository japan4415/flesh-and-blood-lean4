module

import FabCards.HNT
import FabCards.MPW
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.MPW
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.FirstKeywordAttacks

open Fab FabCards FabTest.CruSimulationFixtures

private def attack (stealth : Bool) : CardDef :=
  let name := "Keyword-history attack " ++ toString stealth
  { id := ⟨name⟩,
    front := { name, types := [.action], subtypes := [.attack], power := some 2,
                keywords := if stealth then [.stealth] else [], cost := some { actionPoints := 1 } } }

private def weapon (sword : Bool) : CardDef :=
  let name := "Keyword-history weapon " ++ toString sword
  { id := ⟨name⟩,
    front := { name, types := [.weapon], subtypes := [if sword then .sword else .dagger, .oneHanded],
                power := some 2, abilities := [WTR.weaponAttackAbility 0] } }

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[attack true, attack false] ++ cards⟩, active := some payer,
      turn := 4, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 5, resources := 6 }

private def act (action : ActionKind) : Action := ⟨.player payer, action⟩

private def startAttack (s : GameState) (action : ActionKind) : Option GameState :=
  runActions s (act action :: passBoth)

private def finishAttack (s : GameState) : Option GameState :=
  runActions s (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth ++ passBoth)

private def keywordSequence (hero : CardDef) (otherOwns : Bool) (expectFirst : Bool) : Option Bool := do
  let (s, _) ← placeCard (board [hero]) (if otherOwns then opponent else payer) .hero hero
  let (s, nonqualifying) ← placeInHand s payer (attack false)
  let (s, one) ← placeInHand s payer (attack true)
  let (s, two) ← placeInHand s payer (attack true)
  let irrelevant ← startAttack s (.playCard nonqualifying)
  let plainLink ← irrelevant.combat.bind CombatChain.activeLink?
  let later ← finishAttack irrelevant
  let first ← startAttack later (.playCard one)
  let firstLink ← first.combat.bind CombatChain.activeLink?
  let settled ← finishAttack first
  let second ← startAttack settled (.playCard two)
  let secondLink ← second.combat.bind CombatChain.activeLink?
  let (reset, _) ← microStep { second with pending := [.endTurnCleanup payer] }
  return hero.wfBool && !linkHasKeyword irrelevant plainLink .goAgain &&
    linkHasKeyword first firstLink .goAgain == expectFirst &&
    !linkHasKeyword second secondLink .goAgain &&
    first.attackKeywordsThisTurn.contains (payer, .stealth) && reset.attackKeywordsThisTurn.isEmpty

#guard keywordSequence OUT.OUT_003 false true == some true
#guard keywordSequence OUT.OUT_003 true false == some true
#guard keywordSequence HNT.HNT_261 false true == some true
#guard keywordSequence HNT.HNT_261 true true == some true

private def previousOtherHero (hero : CardDef) (expected : Bool) : Option Bool := do
  let (s, _) ← placeCard (board [hero]) payer .hero hero
  let (s, one) ← placeInHand s payer (attack true)
  let s := { s with attackKeywordsThisTurn := [(opponent, .stealth)] }
  let attack ← startAttack s (.playCard one)
  let link ← attack.combat.bind CombatChain.activeLink?
  return linkHasKeyword attack link .goAgain == expected

#guard previousOtherHero OUT.OUT_003 true == some true
#guard previousOtherHero HNT.HNT_261 false == some true

private def rush : Option Bool := do
  let card := MPW.MPW_063_Y
  let sword := weapon true
  let dagger := weapon false
  let (s, spell) ← placeInHand (board [card, sword, dagger]) payer card
  let (s, firstSword) ← placeCard s payer .weapon sword
  let (s, secondSword) ← placeCard s payer .weapon sword
  let (s, off) ← placeCard s payer .weapon dagger
  let prepared ← runActions s (act (.playCard spell) :: passBoth)
  let irrelevant ← startAttack prepared (.attackWeapon off)
  let irrelevantLink ← irrelevant.combat.bind CombatChain.activeLink?
  let ready ← finishAttack irrelevant
  let first ← startAttack ready (.attackWeapon firstSword)
  let firstLink ← first.combat.bind CombatChain.activeLink?
  let ready ← finishAttack first
  let second ← startAttack ready (.attackWeapon secondSword)
  let secondLink ← second.combat.bind CombatChain.activeLink?
  return card.wfBool && !linkHasKeyword irrelevant irrelevantLink .goAgain &&
    linkHasKeyword first firstLink .goAgain && !linkHasKeyword second secondLink .goAgain &&
    linkAttackPower first firstLink == 2 && linkAttackPower second secondLink == 3

#guard rush == some true

end FabTest.FirstKeywordAttacks
