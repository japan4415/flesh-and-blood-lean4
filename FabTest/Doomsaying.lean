module

import FabDriver.DecisionProgress
meta import FabDriver.DecisionProgress

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.Doomsaying

open Fab FabCards FabTest.CruSimulationFixtures

private def doom := CounterKind.named "doom"
private def prophecy := PEN.PEN_097_R

private def fixture (aura : Bool) : CardDef :=
  let name := if aura then "Doomsaying fixture aura" else "Doomsaying fixture item"
  { id := ⟨name⟩, front := { name, types := [.action], subtypes := [if aura then .aura else .item] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[prophecy, fixture true, fixture false, WTR.WTR_075]⟩,
    active := some payer, turn := 4, turnOrder := [payer, opponent],
    phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }

private def pickedIn (effect : Effect) (id : ObjId) : Bool :=
  match effect with
  | .prim (.destroyCards _ (.collectPermanents _ _ _ selected _ _)) => selected.getLast? == some id
  | _ => false

private def selection (state : GameState) (player : PlayerId) (id : ObjId) : Option Nat := do
  let some (.chooseModal _ _ _ _ choices (some chooser)) := state.pending.head? | none
  if chooser != player then none else choices.findIdx? (pickedIn · id)

private def choose (state : GameState) (player : PlayerId) (id : ObjId) : Option GameState := do
  let index ← selection state player id
  runActions state [⟨.player player, .pickMode index⟩]

private def prepare (state : GameState) : Option GameState := do
  let (waiting, _) ← (advance 64 { state with pending := [.endPhaseStart payer] } []).toOption
  let [trigger] := waiting.pendingTriggers | none
  runActions waiting [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]

private def multiple : Option Bool := do
  let (s, card) ← placeInHand board payer prophecy
  let (s, a) ← placeCard s payer .permanent (fixture true)
  let (s, b) ← placeCard s payer .permanent (fixture true)
  let (s, other) ← placeCard s opponent .permanent (fixture true)
  let (s, item) ← placeCard s opponent .permanent (fixture false)
  let (s, token) ← addObject s (.player opponent .permanent)
    { kind := .token WTR.WTR_075.id, owner := opponent, controller := opponent, timestamp := ⟨0⟩ } .top
  let played ← runActions s (⟨.player payer, .playCard card⟩ :: passBoth)
  let source ← (played.zone (.player payer .permanent)).find? fun id =>
    (played.cardDefOf? id).any (·.id == prophecy.id)
  let preset := updateSingleObject played source (·.addCounterVal doom 1)
  let choosing ← prepare preset
  let first ← choose choosing payer a
  let second ← choose first payer b
  let some (.selection 1 2 true options) := FabDriver.decisionProgress first payer [] | none
  guard (options.contains b && !options.contains a)
  guard ((FabDriver.decisionProgress second payer []).isNone)
  let some (.selection 0 2 true _) := FabDriver.decisionProgress second opponent [] | none
  let rivalFirst ← choose second opponent token
  let finished ← choose rivalFirst opponent other
  return prophecy.wfBool && (played.poolOf payer).actionPoints == 1 &&
    (choosing.obj? source).any (fun obj => obj.counterCount doom == 2) &&
    (selection first payer a).isNone && (selection second opponent item).isNone &&
    [a, b, token, other].all (fun id => (rivalFirst.locate id).isSome && (finished.locate id).isNone) &&
    (finished.locate item).isSome && (finished.locate source).isSome

#guard multiple == some true

private def fewerThanRequired : Option Bool := do
  let (s, source) ← placeCard board payer .permanent prophecy
  let (s, rival) ← placeCard s opponent .permanent (fixture true)
  let before := updateSingleObject s source (·.addCounterVal doom 3)
  let choosing ← prepare before
  let some (.selection 0 1 true _) := FabDriver.decisionProgress choosing payer [] | none
  let selected ← choose choosing payer source
  let finished ← choose selected opponent rival
  return (finished.locate source).isNone && (finished.locate rival).isNone

#guard fewerThanRequired == some true

end FabTest.Doomsaying
