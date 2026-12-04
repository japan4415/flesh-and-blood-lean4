module

import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.ZenithBlade

open Fab FabCards FabTest.CruSimulationFixtures

private def zenith := MPW.MPW_005

private inductive Preparation where
  | sharpened
  | ordinaryCounter
  | none

private def ready (preparation : Preparation) : Option (GameState × ObjId) := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[zenith]⟩, active := some payer
    turn := 3, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 2 }
  let (s, weapon) ← placeCard s payer .weapon zenith
  let s := match preparation with
    | .sharpened => (execPrim s payer weapon [] (.sharpen (.declared weapon))).1
    | .ordinaryCounter => (execPrim s payer weapon [] (.addCounter (.declared weapon) .plusOnePower (.const 1))).1
    | .none => s
  return (s, weapon)

private def swing (s : GameState) (weapon : ObjId) : Option (GameState × ChainLink) := do
  let state ← runActions s (⟨.player payer, .attackWeapon weapon⟩ :: passBoth ++ passBoth)
  let link ← state.combat.bind CombatChain.activeLink?
  return (state, link)

private def firstAttack (preparation : Preparation) (expected : Bool) : Option Bool := do
  let (s, weapon) ← ready preparation
  let (attacking, link) ← swing s weapon
  return zenith.wfBool && linkAttackPower attacking link == (match preparation with | .none => 3 | _ => 4) &&
    link.priorSourceWeaponAttacks == 0 && linkHasKeyword attacking link .goAgain == expected

private def secondAttack : Option Bool := do
  let (s, weapon) ← ready .sharpened
  let extra : ContinuousEffect := {
    id := s.nextTimestamp, source := weapon, controller := payer, target := .obj weapon
    op := .allowWeaponAttack, duration := .thisTurn, timestamp := ⟨s.nextTimestamp⟩ }
  let (first, _) ← swing { s with activeEffects := [extra], nextTimestamp := s.nextTimestamp + 1 } weapon
  let resolved ← runActions first (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth ++ passBoth)
  let (attacking, link) ← swing resolved weapon
  let firstLink ← ((attacking.combat.map (·.links)).getD [])[1]?
  return (resolved.poolOf payer).actionPoints == 1 && (attacking.poolOf payer).resources == 0 &&
    link.priorSourceWeaponAttacks == 1 && !linkHasKeyword attacking link .goAgain &&
    firstLink.priorSourceWeaponAttacks == 0 && firstLink.attack.all (!(attacking.zone .combatChain).contains ·)

#guard firstAttack .sharpened true == some true
#guard firstAttack .ordinaryCounter false == some true
#guard firstAttack .none false == some true
#guard secondAttack == some true

end FabTest.ZenithBlade
