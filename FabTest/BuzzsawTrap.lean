module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.BuzzsawTrap

open Fab FabCards FabTest.CruSimulationFixtures

private def trap := OUT.OUT_102_B

private def strike : CardDef := {
  id := ⟨"Buzzsaw attack fixture"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack]
    power := some 4, cost := some { actionPoints := 1 } } }

private def sword : CardDef := {
  id := ⟨"Buzzsaw weapon fixture"⟩
  front := {
    name := "Fixture Weapon", types := [.weapon], subtypes := [.sword, .oneHanded], power := some 4
    abilities := [.activated .action false { actionPoints := 1 } [] none false {
      body := .prim .weaponAttack }] } }

private def pay (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def openAttack (s : GameState) (weapon : Bool) : Option GameState := do
  let (s, id) ← if weapon then placeCard s payer .weapon sword else placeInHand s payer strike
  let attack := if weapon then .attackWeapon id else .playCard id
  runActions s (pay attack :: passBoth ++ passBoth)

private def modifyPower (s : GameState) (attack : ObjId) (amount : Int) : GameState :=
  applyChainLinkMod s payer attack [] (.paidAttack attack) (.addPower (.const amount)) .thisChainLink

private def scenario (weapon qualify : Bool) : Option Bool := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[trap, strike, sword]⟩, active := some payer
    turn := 4, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, held) ← placeInHand s opponent trap
  let opened ← openAttack s weapon
  let link ← opened.combat.bind CombatChain.activeLink?
  let attack ← link.attack
  let source := link.attackSource.getD attack
  let prepared := if qualify then
      let counted := updateSingleObject opened source (·.addCounterVal .plusOnePower 1)
      modifyPower (modifyPower counted attack 2) attack (-1)
    else opened
  let before ← prepared.combat.bind CombatChain.activeLink?
  let reaction ← runActions prepared (defend .defendDone :: passBoth ++ [pay .pass])
  let played ← runActions reaction (defend (.playCard held) :: passBoth.reverse)
  let settled ← if qualify then resolveSingleTrigger played else some played
  let after ← settled.combat.bind CombatChain.activeLink?
  let late := modifyPower settled attack 3
  let updated ← late.combat.bind CombatChain.activeLink?
  return trap.wfBool && linkAttackPower prepared before == (if qualify then 6 else 4) &&
    played.pendingTriggers.length == (if qualify then 1 else 0) &&
    linkAttackPower settled after == (if qualify then 3 else 4) &&
    linkAttackPower late updated == (if qualify then 3 else 7) &&
    (!weapon || !qualify || objEffectivePower late source == some 5)

#guard scenario false true == some true
#guard scenario true true == some true
#guard scenario false false == some true

end FabTest.BuzzsawTrap
