module

import FabCards.ROS
import FabCards.ARC
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabCards.ARC
meta import FabTest.CruSimulationFixtures

namespace FabTest.MachinationsOfDominion

open Fab FabCards FabTest.CruSimulationFixtures

private def machinations := ROS.ROS_118_B
private def runechant := ARC.ARC_112

private def attack (runeblade : Bool) : CardDef := {
  id := ⟨"Machinations fixture " ++ toString runeblade⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 4
    supertypes := [if runeblade then .class_ .runeblade else .generic]
    cost := some { actionPoints := 1 } } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (matchClass makeAura : Bool) : Option Bool := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[machinations, runechant, attack true, attack false]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  let base := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, mach) ← placeInHand base payer machinations
  let powered ← runActions s (act (.playCard mach) :: passBoth)
  let (s, held) ← placeInHand powered payer (attack matchClass)
  let attacking ← runActions s (act (.playCard held) :: passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let token : Effect := .prim (.createToken .controller runechant.id 1)
  let after ← if !makeAura then some attacking else
    ((advance 64 { attacking with
      pending := .run payer source false [] [token] :: attacking.pending } []).toOption).map Prod.fst
  let live ← after.combat.bind CombatChain.activeLink?
  let nextAttackEffect := after.activeEffects.any fun effect => match effect.target with
    | .nextAttackCard _ _ => true
    | _ => false
  return machinations.wfBool && !(linkHasKeyword attacking link .goAgain) &&
    linkHasKeyword after live .overpower == matchClass &&
    linkHasKeyword after live .goAgain == (matchClass && makeAura) &&
    nextAttackEffect == !matchClass

#guard scenario true false == some true
#guard scenario true true == some true
#guard scenario false true == some true

end FabTest.MachinationsOfDominion
