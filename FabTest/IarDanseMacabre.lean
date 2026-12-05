module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.IarDanseMacabre

open Fab FabTest.CruSimulationFixtures

private def ally : CardDef := {
  id := ⟨"Danse test ally"⟩, front := {
    name := "Danse test ally", types := [.action], subtypes := [.ally],
    power := some 2, life := some 2, cost := some { actionPoints := 1 },
    abilities := [.activated .action false { actionPoints := 1 } [] none false { body := .prim .allyAttack }] } }

private def dance (accept : Bool) : Option Bool := do
  let equipment := FabCards.IAR.IAR_091
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[equipment, ally]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let state := ((setup.setLife payer 30).setLife opponent 30).setPool payer {
    actionPoints := 2, resources := 2 }
  let (state, legs) ← placeCard state payer .legs equipment
  let (state, other) ← placeCard state payer .permanent ally
  let (state, played) ← placeInHand state payer ally
  let entered ← runActions state (⟨.player payer, .playCard played⟩ :: passBoth)
  let entrant ← (entered.zone (.player payer .permanent)).find? (· != other)
  let choosing ← resolveSingleTrigger entered
  let paid ← runActions choosing [⟨.player payer, .pickMay accept⟩]
  let attack : Action := ⟨.player payer, .activateAbility entrant 0⟩
  let fighting ← runActions paid (attack :: passBoth ++ passBoth)
  let active ← fighting.combat.bind CombatChain.activeLink?
  let endPhase := beginEndPhase paid payer []
  let shortened := { endPhase with pending := [.flushTriggers, .resolveStack] }
  let (ready, _) ← (advance 64 shortened []).toOption
  let final ← if accept then
    match ready.pendingTriggers with
    | [trigger] => runActions ready [⟨.player payer, .pickTriggerStart payer⟩,
        ⟨.player payer, .pickTrigger trigger.id⟩]
    | _ => none
    else some ready
  return equipment.wfBool && (paid.obj? legs).any (·.tapped) == accept &&
    (paid.poolOf payer).resources == (if accept then 0 else 2) &&
    linkHasKeyword fighting active .goAgain == accept &&
    !fighting.activeEffects.any (fun effect => effect.target == .nextPermanentAttack entrant) &&
    final.locate other == some (.player payer .permanent) && (final.locate entrant).isNone == accept

#guard dance true == some true
#guard dance false == some true

end FabTest.IarDanseMacabre
