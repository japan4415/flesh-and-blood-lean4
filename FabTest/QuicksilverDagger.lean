module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.QuicksilverDagger

open Fab FabCards FabTest.CruSimulationFixtures

private def dagger := DYN.DYN_069

private def sword (printed : Bool) : CardDef := {
  id := ⟨if printed then "Quicksilver printed sword" else "Quicksilver sword"⟩
  front := {
    name := "Fixture One-Handed Sword", types := [.weapon], subtypes := [.sword, .oneHanded]
    power := some 2
    abilities := [WTR.weaponAttackAbility 1] ++
      if printed then [.static_ none .self_ (.grantKeyword .goAgain)] else [] } }

private def board (blade : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, active := some payer, turn := 4, phase := .actionPhase
    turnOrder := [payer, opponent], pending := [.priority payer 0]
    cards := ⟨[dagger, blade, CRU.CRU_091_R]⟩ }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (printed grant : Bool) : Option Bool := do
  let blade := sword printed
  let (s, quicksilver) ← placeCard (board blade) payer .weapon dagger
  let (s, other) ← placeCard s payer .weapon blade
  let (s, setup) ← placeInHand s payer CRU.CRU_091_R
  let prepared ← if grant then runActions s (act (.playCard setup) :: passBoth) else some s
  let attacking ← runActions prepared (act (.attackWeapon other) :: passBoth ++ passBoth)
  let first ← attacking.combat.bind CombatChain.activeLink?
  let resolved ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth ++ passBoth)
  let second ← runActions resolved (act (.attackWeapon quicksilver) :: passBoth)
  let link ← second.combat.bind CombatChain.activeLink?
  let expected := grant && !printed
  return dagger.wfBool && prepared.weaponsGainedGoAgainThisTurn.isEmpty &&
    linkHasKeyword attacking first .goAgain == (printed || grant) &&
    resolved.weaponsGainedGoAgainThisTurn.contains other == expected &&
    (resolved.characteristics quicksilver).any (·.keywords.contains .goAgain) == expected &&
    link.attackSource == some quicksilver && linkHasKeyword second link .goAgain == expected

private def excludeOwnGain : Option Bool := do
  let (s, weapon) ← placeCard (board (sword false)) payer .weapon dagger
  let (s, setup) ← placeInHand s payer CRU.CRU_091_R
  let prepared ← runActions s (act (.playCard setup) :: passBoth)
  let attacking ← runActions prepared (act (.attackWeapon weapon) :: passBoth ++ passBoth)
  let resolved ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  return resolved.weaponsGainedGoAgainThisTurn.contains weapon &&
    !resolved.anotherWeaponGainedGoAgain payer weapon

#guard scenario false true == some true
#guard scenario true false == some true
#guard scenario false false == some true
#guard excludeOwnGain == some true

end FabTest.QuicksilverDagger
