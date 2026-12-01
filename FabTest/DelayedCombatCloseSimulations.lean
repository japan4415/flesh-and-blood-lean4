module

import FabCards.MON
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.MON
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.DelayedCombatCloseSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef :=
  { id := ⟨"Delayed close fixture attack"⟩
    front := {
      name := "Delayed close fixture attack", types := [.action], subtypes := [.attack],
      power := some 7, cost := some { actionPoints := 1 } } }

private def board (cards : List CardDef) : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨attack :: SUP.SUP_241 :: cards⟩,
    turn := 5, active := some payer, turnOrder := [payer, opponent], phase := .actionPhase,
    pending := [.priority payer 0] }
  (((state.setLife payer 26).setLife opponent 26).setPool payer { resources := 8, actionPoints := 3 })
    |>.setPool opponent { resources := 3 }

private def blockWith (card : CardDef) (zone : ZoneKind := .hand) :
    Option (GameState × ObjId) := do
  let (s, source) ← placeInHand (board [card]) payer attack
  let (s, blocker) ← placeCard s opponent zone card
  let defense ← runActions s (⟨.player payer, .playCard source⟩ :: (passBoth ++ passBoth))
  let announced ← runActions defense [⟨.player opponent, .defendCard blocker⟩]
  let link ← announced.combat.bind CombatChain.activeLink?
  let id ← link.defending.head?
  return (announced, id)

private def stackSingle (s : GameState) (controller : PlayerId) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s [⟨.player payer, .pickTriggerStart controller⟩,
    ⟨.player controller, .pickTrigger trigger.id⟩]

private def finishDefend (s : GameState) : Option GameState := do
  let chosen ← runActions s [⟨.player opponent, .defendDone⟩]
  let stacked ← stackSingle chosen opponent
  runActions stacked passBoth

private def closePasses := passBoth ++ passBoth ++ passBoth ++ passBoth

private def iron (card : CardDef) (zone : ZoneKind) (pays : Bool) : Option Bool := do
  let (defended, id) ← blockWith card zone
  let offered ← finishDefend defended
  let paid ← runActions offered [⟨.player opponent, .pickMay pays⟩]
  let link ← paid.combat.bind CombatChain.activeLink?
  let closing ← runActions paid closePasses
  let resolved ← if pays then stackSingle closing opponent else some closing
  return linkTotalDefense paid link == (if pays then 2 else 0) &&
    (paid.poolOf opponent).resources == (if pays then 2 else 3) &&
    (resolved.locate id == some (.player opponent zone)) == !pays &&
    (resolved.zone (.player opponent .graveyard)).length == (if pays then 1 else 0)

#guard [(MON.MON_241, .head), (MON.MON_242, .chest), (MON.MON_243, .arms), (MON.MON_244, .legs)].all
  fun (card, zone) => iron card zone true == some true && iron card zone false == some true

private def carrionDefense : Option Bool := do
  let (defended, id) ← blockWith MON.MON_187 .chest
  let ready ← finishDefend defended
  let closing ← runActions ready closePasses
  let settled ← stackSingle closing opponent
  return ready.delayedTriggers.any (·.watch == .combatClose) &&
    closing.locate id == some .combatChain &&
    settled.delayedTriggers.isEmpty && (settled.zone (.player opponent .banished)).length == 1

#guard carrionDefense == some true

private def carrionStart (life : Int) : Option Bool := do
  let (s, id) ← placeCard ((board [MON.MON_187]).setLife payer life) payer .chest MON.MON_187
  let opening := { s with
    phase := .startPhase, pending := [.startPhaseWork payer, .actionPhaseStart payer] }
  let (waiting, _) ← (advance 64 opening []).toOption
  let settled ← stackSingle waiting payer
  return (settled.locate id).isSome == decide (life > 13) &&
    (settled.zone (.player payer .banished)).length == (if life ≤ 13 then 1 else 0)

#guard carrionStart 13 == some true
#guard carrionStart 14 == some true

private def oldFavorite (raised : Bool) : Option Bool := do
  let (defended, id) ← blockWith SUP.SUP_023_Y
  let defense : ContinuousEffect := {
    id := defended.nextTimestamp, source := id, controller := opponent, target := .obj id,
    op := .addDefense 3, duration := .thisTurn, timestamp := ⟨defended.nextTimestamp⟩ }
  let setup := if raised then { defended with activeEffects := [defense] } else defended
  let ready ← finishDefend setup
  let closing ← runActions ready closePasses
  let settled ← if raised then stackSingle closing opponent else some closing
  return (settled.zone (.player opponent .deck)).length == (if raised then 1 else 0) &&
    (settled.zone (.player opponent .graveyard)).length == (if raised then 0 else 1)

#guard oldFavorite false == some true
#guard oldFavorite true == some true

private def favoriteAttacks (cheered : Bool) : Option Bool := do
  let state := board [SUP.SUP_023_Y]
  let state := if cheered then { state with crowdResponsesThisTurn := [(payer, .cheer)] } else state
  let (s, id) ← placeInHand state payer SUP.SUP_023_Y
  let waiting ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let stacked ← stackSingle waiting payer
  let rewarded ← runActions stacked passBoth
  return controlledPermanentCount rewarded payer SUP.SUP_241.id == (if cheered then 1 else 0)

#guard favoriteAttacks false == some true
#guard favoriteAttacks true == some true

end FabTest.DelayedCombatCloseSimulations
