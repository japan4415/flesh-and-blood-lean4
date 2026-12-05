module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.GoldTheftHistory

open Fab FabCards FabTest.CruSimulationFixtures

private def gold := DYN.DYN_243
private def hook := SEA.SEA_125
private def loan := SEA.SEA_131_Y
private def fingers := SEA.SEA_184
private def attack : CardDef :=
  { id := ⟨"Fixture Pirate attack"⟩
    front := {
      name := "Fixture Pirate attack", supertypes := [.class_ .pirate], types := [.action]
      subtypes := [.attack], power := some 4, defense := some 2
      cost := some { actionPoints := 1 } } }
private def thief : CardDef :=
  { id := ⟨"Fixture Thief"⟩
    front := {
      name := "Fixture Thief", supertypes := [.class_ .thief], types := [.hero]
      life := some 30, intellect := some 4 } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[gold, hook, loan, fingers, attack, thief]⟩,
    turn := 6, phase := .actionPhase, active := some payer, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 9 }

private def startEnd (s : GameState) : Option GameState :=
  (advance 64 { s with pending := [.endPhaseStart payer] } []).toOption.map Prod.fst

private def endTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]

private def fightHook (opponentHasGold : Bool) : Option Bool := do
  let s := if opponentHasGold then createTokens board opponent gold.id 1 else board
  let (s, source) ← placeCard s payer .arms hook
  let (s, hand) ← placeInHand s payer attack
  let ready ← runActions s (act (.activateAbility source 0) :: passBoth)
  let defending ← runActions ready (act (.playCard hand) :: passBoth ++ passBoth)
  let hit ← runActions defending (defend .defendDone :: passBoth ++ passBoth)
  let choosing ← resolveSingleTrigger hit
  let paid ← if opponentHasGold then runActions choosing [act (.pickMode 0)] else some choosing
  return (paid.obj? source).any (·.tapped) &&
    paid.controlledGoldCount payer == 1 &&
    paid.stoleGoldThisTurn.contains payer == opponentHasGold &&
    paid.objectsCreatedThisTurn.contains (payer, gold.id) == !opponentHasGold &&
    !evalCondition paid payer source false SEA.withoutGoldThisTurn

#guard [true, false].all fun opponentHasGold => fightHook opponentHasGold == some true

private def fingersDefend (withThief : Bool) : Option Bool := do
  let s := createTokens board payer gold.id 1
  let s ← if withThief then (placeCard s opponent .hero thief).map Prod.fst else some s
  let (s, equip) ← placeCard s opponent .arms fingers
  let (s, hand) ← placeInHand s payer attack
  let defending ← runActions s (act (.playCard hand) :: passBoth ++ passBoth)
  let blocked ← runActions defending [defend (.defendCard equip), defend .defendDone]
  if !withThief then return blocked.pendingTriggers.isEmpty
  let choosing ← resolveSingleTrigger blocked
  let done ← runActions choosing [defend (.pickMode 0)]
  return done.controlledGoldCount payer == 0 && done.controlledGoldCount opponent == 1 &&
    done.stoleGoldThisTurn == [opponent] && done.objectsCreatedThisTurn.isEmpty

#guard [true, false].all fun withThief => fingersDefend withThief == some true

private def unpaidLoan (discard : Bool) : Option Bool := do
  let (s, card) ← placeInHand board payer loan
  let entry ← runActions s (act (.playCard card) :: passBoth)
  let rich ← resolveSingleTrigger entry
  let source ← (rich.zone (.player payer .permanent)).find? fun id =>
    (rich.cardDefOf? id).any (·.id == loan.id)
  let (s, filler) ← placeInHand rich payer attack
  let due ← startEnd { s with objectsCreatedThisTurn := [] }
  let offer ← endTrigger due
  let done ← runActions offer [act (.pickMode (if discard then 1 else 0))]
  return rich.controlledGoldCount payer == 2 &&
    !evalCondition rich payer source false SEA.withoutGoldThisTurn &&
    done.locate source == none && (done.lifeOf payer == (if discard then 30 else 28)) &&
    (done.zone (.player payer .hand)).contains filler == !discard

#guard [true, false].all fun discard => unpaidLoan discard == some true

end FabTest.GoldTheftHistory
