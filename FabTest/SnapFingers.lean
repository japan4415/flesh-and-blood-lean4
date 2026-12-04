module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.SnapFingers

open Fab FabCards FabTest.CruSimulationFixtures

private def snap := OMN.OMN_050
private def lightning : CardDef := {
  id := ⟨"Snap Lightning"⟩, front := {
    name := "Fixture Lightning Attack", types := [.action], subtypes := [.attack],
    supertypes := [.talent .lightning], power := some 4, defense := some 3,
    abilities := [.triggered (.onDealDamage 1 true) false none none {
      body := .prim (.gainLife .controller (.const 2)) }],
    cost := some { actionPoints := 1 } } }
private def other : CardDef := {
  id := ⟨"Snap Other"⟩, front := {
    lightning.front with name := "Fixture Other Attack", supertypes := [], abilities := [] } }
private def act (p : PlayerId) (kind : ActionKind) : Action := ⟨.player p, kind⟩
private def passPriority (s : GameState) : Option GameState := do
  let action ← (legalActions s).find? (·.kind == .pass)
  runActions s [action]

private def snapOutcome (defending : Bool) : Option Bool := do
  let player := if defending then opponent else payer
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[snap, lightning, other]⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((setup.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 1 }
  let s := s.setPool opponent { resources := 1 }
  let (s, gear) ← placeCard s player .arms snap
  let (s, attacker) ← placeInHand s payer (if defending then other else lightning)
  let (s, blocker) ← placeInHand s opponent (if defending then lightning else other)
  let attack ← runActions s (act payer (.playCard attacker) :: passBoth ++ passBoth)
  let reaction ← runActions attack [act opponent (.defendCard blocker), act opponent .defendDone]
  let ready ← if defending then passPriority reaction else some reaction
  let chain ← ready.combat
  let link ← chain.activeLink?
  let attacking ← link.attack
  let [defender] := link.defending | none
  let target := if defending then defender else attacking
  let rejected := if defending then attacking else defender
  let activate (id : ObjId) := act player (.activateAbility gear 0 (some id))
  let resolvedLink := { ready with combat := some { chain with step := .resolution } }
  let paid ← runActions ready [activate target]
  let done ← passPriority paid >>= passPriority
  return snap.wfBool && (legalActions ready).contains (activate target) &&
    !(legalActions ready).contains (activate rejected) &&
    !(legalActions resolvedLink).contains (activate target) &&
    (paid.zone (.player player .arms)).isEmpty && (paid.poolOf player).resources == 0 &&
    done.lifeOf opponent == 29 && done.lifeOf payer == 30 &&
    done.pendingTriggers.length == (if defending then 0 else 1) &&
    done.arcaneDamageThisTurn.any (fun hit =>
      hit.source == target && hit.target == opponent && hit.controller == player && hit.amount == 1)

#guard snapOutcome false == some true
#guard snapOutcome true == some true

end FabTest.SnapFingers
