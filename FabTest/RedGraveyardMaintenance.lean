module

import FabCards.SUP
import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.RedGraveyardMaintenance

open Fab FabCards FabTest.CruSimulationFixtures

private def cardWithColor (color : ColorStrip) : CardDef :=
  let name := "Upkeep sample " ++ toString (repr color)
  { id := ⟨name⟩, front := { name, color := some color, types := [.action] } }

private def ally (dragon : Bool) : CardDef :=
  let name := "Upkeep Ally " ++ toString dragon
  { id := ⟨name⟩
    front := {
      name
      types := [.token]
      subtypes := if dragon then [.ally, .dragon] else [.ally]
      power := some 2
      life := some 2
      abilities := [.activated .action false { actionPoints := 1 } [] none false { body := .prim .allyAttack }] } }

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[cardWithColor .red, cardWithColor .blue, ally true, ally false] ++ cards⟩,
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase,
      pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 4, resources := 6 }

private def act (choice : ActionKind) : Action := ⟨.player payer, choice⟩

private def upkeep (card : CardDef) (counter : CounterKind) (pay enough : Bool) : Option Bool := do
  let (s, source) ← placeCard (board [card]) payer .permanent card
  let (s, first) ← placeCard s payer .graveyard (cardWithColor .red)
  let (s, second) ← placeCard s (if enough then payer else opponent) .graveyard (cardWithColor .red)
  let (s, blue) ← placeCard s payer .graveyard (cardWithColor .blue)
  let (s, hidden) ← placeCard s payer .graveyard (cardWithColor .red)
  let s := updateSingleObject (updateSingleObject s hidden (fun obj => { obj with faceDown := true }))
    source (·.addCounterVal counter 1)
  let (opening, _) ← (advance 64 { s with pending := [.endPhaseStart payer] } []).toOption
  let [trigger] := opening.pendingTriggers | none
  let deciding ← runActions opening [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let pick (id : Option ObjId) := act (.pickShuffleCard id)
  let complete ← if !enough then some deciding else if !pay then runActions deciding [pick none] else do
    let oneChosen ← runActions deciding [pick (some first)]
    if (legalActions oneChosen).contains (pick none) then none
    else runActions oneChosen [pick (some second), pick none]
  let kept := pay && enough
  return card.wfBool && !(legalActions deciding).contains (pick (some blue)) &&
    !(legalActions deciding).contains (pick (some hidden)) &&
    (complete.obj? source).any (fun obj => obj.counterCount counter == 2) == kept &&
    (complete.locate first).isNone == kept &&
    (complete.zone (.player payer .banished)).length == (if kept then 2 else 0) &&
    ((lifeGainForbidden s payer && lifeGainForbidden s opponent) ==
      (card.id == SUP.SUP_260_R.id)) &&
    (lifeGainForbidden complete opponent == (kept && card.id == SUP.SUP_260_R.id))

#guard [(UPR.UPR_005_R, CounterKind.named "raze"), (SUP.SUP_260_R, .named "sand")].all fun (card, counter) =>
  [true, false].all fun pay => [true, false].all fun enough => upkeep card counter pay enough == some true

private def burn : Option Bool := do
  let card := UPR.UPR_005_R
  let (s, aura) ← placeCard (board [card]) payer .permanent card
  let (s, mundane) ← placeCard s payer .permanent (ally false)
  let (s, dragon) ← placeCard s payer .permanent (ally true)
  let (s, another) ← placeCard s payer .permanent (ally true)
  let attack (state : GameState) (id : ObjId) :=
    runActions state (act (.activateAbility id 0) :: passBoth)
  let finish (state : GameState) :=
    runActions state (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth ++ passBoth)
  let first ← attack s mundane
  let ready ← finish first
  let triggering ← attack ready dragon
  let burned ← resolveSingleTrigger triggering
  let ready ← finish burned
  let twice ← attack ready another
  return first.pendingTriggers.isEmpty && triggering.pendingTriggers.length == 1 &&
    burned.arcaneDamageFrom dragon == 1 && burned.arcaneDamageFrom aura == 0 &&
    twice.pendingTriggers.isEmpty

#guard burn == some true

end FabTest.RedGraveyardMaintenance
