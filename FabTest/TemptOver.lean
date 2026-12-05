module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.TemptOver

open Fab FabCards FabTest.CruSimulationFixtures

private def tempt := OMN.OMN_215_Y
private def auraToken : CardDef := {
  id := ⟨"Tempt Over Aura Token"⟩, front := {
    name := "Fixture Aura Token", types := [.token], subtypes := [.aura] } }
private def auraCard : CardDef := {
  id := ⟨"Tempt Over Aura Card"⟩, front := {
    name := "Fixture Aura Card", types := [.action], subtypes := [.aura] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[tempt, auraToken, auraCard]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def pick (id : Option ObjId) : Action := act (.pickShuffleCard id)

private def borrowed (s : GameState) : Option (GameState × ObjId × ObjId × ObjId) := do
  let (s, attack) ← placeInHand s payer tempt
  let (s, nonToken) ← placeCard s opponent .permanent auraCard
  let ready := createTokens s opponent auraToken.id 2
  let [selected, other] := (ready.zone (.player opponent .permanent)).filter (· != nonToken) | none
  let onStack ← runActions ready (act (.playCard attack) :: passBoth)
  let selecting ← resolveSingleTrigger onStack
  let stolen ← runActions selecting [pick (some selected), pick none]
  if (runActions selecting [pick (some nonToken)]).isSome || (runActions selecting [pick none]).isSome then none
  else some (stolen, selected, other, nonToken)

private def finishesTurn : Option Bool := do
  let (stolen, token, other, nonToken) ← borrowed board
  let marked := updateSingleObject stolen token fun obj => { obj.addCounterVal .plusOnePower 2 with tapped := true }
  let (returned, events) ← (advance 64 { marked with
    pending := [.endTurnFinish, .priority payer 0] } []).toOption
  let object ← returned.obj? token
  return tempt.wfBool && stolen.locate token == some (.player payer .permanent) &&
    (stolen.obj? token).any (fun obj => obj.controller == payer && obj.owner == opponent) &&
    returned.locate token == some (.player opponent .permanent) &&
    returned.locate other == some (.player opponent .permanent) &&
    returned.locate nonToken == some (.player opponent .permanent) &&
    events == [.changedControl token payer opponent] &&
    object.controller == opponent && object.owner == opponent &&
    object.tapped && object.plusPowerCounters == 2 && returned.delayedTriggers.isEmpty

private def absentAtTurnEnd : Option Bool := do
  let (stolen, token, _, _) ← borrowed board
  let (removed, _) := destroyObject stolen token
  let (finished, events) ← (advance 64 { removed with
    pending := [.endTurnFinish, .priority payer 0] } []).toOption
  return finished.locate token == none && events.isEmpty && finished.delayedTriggers.isEmpty

#guard finishesTurn == some true
#guard absentAtTurnEnd == some true

end FabTest.TemptOver
