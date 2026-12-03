module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.AllyAndGraveyardEquipment

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef :=
  { id := ⟨"Graveyard equipment test attack"⟩
    front := {
      name := "Graveyard equipment test attack", types := [.action], subtypes := [.attack]
      power := some 5, defense := some 2, cost := some { actionPoints := 1 } } }

private def ally : CardDef :=
  { id := ⟨"Graveyard equipment test ally"⟩
    front := {
      name := "Graveyard equipment test ally", types := [.action], subtypes := [.ally]
      life := some 5, power := some 2 } }

private def pitchable (name : String) (color : ColorStrip) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], color := some color, pitch := some (if color == .blue then 3 else 2) } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4, phase := .actionPhase
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 6, actionPoints := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def trench (take : Bool) : Option Bool := do
  let card := PEN.PEN_168
  let blue := pitchable "Graveyard blue choice" .blue
  let yellow := pitchable "Graveyard yellow card" .yellow
  let (s, source) ← placeCard (board [card, attack, blue, yellow]) opponent .chest card
  let (s, good) ← placeCard s opponent .graveyard blue
  let (s, hidden) ← placeCard s opponent .graveyard blue
  let (s, wrong) ← placeCard s opponent .graveyard yellow
  let (s, other) ← placeCard s payer .graveyard blue
  let (s, fromHand) ← placeInHand s payer attack
  let ready := updateSingleObject s hidden (fun object => { object with faceDown := true })
  let attackLayer ← runActions ready (act (.playCard fromHand) :: passBoth ++ passBoth)
  let defending ← runActions attackLayer [defAct (.defendCard source), defAct .defendDone]
  let choice ← resolveSingleTrigger defending
  let pick (id : ObjId) := defAct (.pickShuffleCard (some id))
  let candidates := legalActions choice
  let accepted ← if take then runActions choice [pick good] else some choice
  let (done, events) ← (step 64 accepted (defAct (.pickShuffleCard none))).toOption
  let credited := events.any fun
    | .pitched player _ resources _ => player == opponent && resources == 3
    | _ => false
  return card.wfBool && candidates.contains (pick good) &&
    [hidden, wrong, other].all (fun id => !(candidates.contains (pick id))) &&
    (done.poolOf opponent).resources == (if take then 3 else 0) && credited == take &&
    (done.zone (.player opponent .pitch)).length == (if take then 1 else 0) &&
    (done.locate good).isNone == take

#guard [false, true].all fun take => trench take == some true

private def scuttle (tapped : Bool) : Option Bool := do
  let card := PEN.PEN_155
  let (s, source) ← placeCard (board [card, ally]) payer .legs card
  let (s, target) ← placeCard s payer .permanent ally
  let (s, enemy) ← placeCard s opponent .permanent ally
  let s := updateSingleObject s target (fun object => { object with tapped })
  let s := { s with active := some opponent, pending := [.priority payer 1] }
  let activate (id : ObjId) := act (.activateAbility source 0 (some id))
  let available := legalActions s
  let resolved ← runActions s (activate target :: passBoth)
  let (endPhase, _) ← (advance 64 { resolved with pending := [.endPhaseStart opponent] } []).toOption
  let [trigger] := endPhase.pendingTriggers | none
  let done ← runActions endPhase ([defAct (.pickTriggerStart payer), act (.pickTrigger trigger.id)])
  return card.wfBool && available.contains (activate target) && !(available.contains (activate enemy)) &&
    (resolved.locate source).isNone && (resolved.poolOf payer).resources == 4 &&
    (resolved.obj? target).any (!·.tapped) && (done.locate target).isNone && (done.locate enemy).isSome

#guard [false, true].all fun tapped => scuttle tapped == some true

end FabTest.AllyAndGraveyardEquipment
