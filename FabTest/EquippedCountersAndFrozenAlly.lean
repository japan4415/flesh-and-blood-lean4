module

import FabCards.MPG
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.EquippedCountersAndFrozenAlly

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 30).setLife opponent 30).setPool payer { resources := 8, actionPoints := 2 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def shield : CardDef :=
  { id := ⟨"repair-test-shield"⟩
    front := { name := "Fixture Guardian off-hand", types := [.equipment], subtypes := [.offHand]
               supertypes := [.class_ .guardian], defense := some 3 } }

private def genericShield : CardDef :=
  { shield with id := ⟨"repair-test-generic-shield"⟩, front := { shield.front with supertypes := [] } }

private def counterCount (s : GameState) (id : ObjId) : Nat :=
  ((s.obj? id).map (·.counterCount .minusOneDefense)).getD 0

private def repair (x : Nat) (equipped : Bool) : Option Bool := do
  let card := FabCards.MPG.MPG_021_B
  let start := board [card, shield, genericShield]
  let (s, deployed) ← placeCard start payer .weapon genericShield
  let (s, target) ← placeCard s payer (if equipped then .weapon else .permanent) shield
  let (s, spare) ← placeCard s payer .permanent shield
  let (s, opposing) ← placeCard s opponent .weapon shield
  let (s, hand) ← placeInHand s payer card
  let s := [deployed, target, spare, opposing].foldl
    (fun state id => updateSingleObject state id (·.addCounterVal .minusOneDefense 2)) s
  let pending ← runActions s ([act (.playCard hand), act (.pickVariableResources (some x))] ++ passBoth)
  let done ← if x != 0 && equipped then do
    let .chooseModal chooser _ _ _ [.prim (.removeCounter (.declared selected) .minusOneDefense (.const amount))]
        _ :: _ := pending.pending | none
    if chooser != payer || selected != target || amount != Int.ofNat x then none else
    runActions pending [act (.pickMode 0)]
  else some pending
  return card.front.wfBool && (done.poolOf payer).resources == 8 - x &&
    counterCount done target == (if equipped then 2 - x else 2) &&
    [deployed, spare, opposing].all (fun id => counterCount done id == 2)

#guard [0, 1, 2, 3].all fun x => [true, false].all fun equipped => repair x equipped == some true

private def ally : CardDef :=
  { id := ⟨"frozen-destruction-test-ally"⟩
    front := { name := "Fixture ally", types := [.action], subtypes := [.ally], life := some 2 } }

private def shatter (removeBeforeResolution : Bool) : Option Bool := do
  let card := FabCards.PEN.PEN_228
  let (s, arms) ← placeCard (board [card, ally, shield]) payer .arms card
  let (s, target) ← placeCard s opponent .permanent ally
  let (s, unfrozen) ← placeCard s opponent .permanent ally
  let (s, hidden) ← placeCard s opponent .permanent ally
  let (s, nonAlly) ← placeCard s opponent .weapon shield
  let frozen := [target, hidden, nonAlly].foldl (fun state id =>
    (execPrim state payer arms [] (.freezeChosenObject id)).1) s
  let ready := updateSingleObject frozen hidden (fun obj => { obj with faceDown := true })
  let activate (id : ObjId) := act (.activateAbility arms 0 (some id))
  let actions := legalActions ready
  let paid ← runActions ready [activate target]
  let resolving := if removeBeforeResolution then (destroyObjToGraveyard paid target).1 else paid
  let done ← runActions resolving passBoth
  return card.front.wfBool && actions.contains (activate target) &&
    [unfrozen, hidden, nonAlly].all (fun id => !(actions.contains (activate id))) &&
    (paid.locate arms).isNone && (paid.locate target).isSome &&
    (done.locate target).isNone && (done.locate unfrozen).isSome &&
    (done.poolOf payer).actionPoints == 2

#guard [true, false].all fun removed => shatter removed == some true

end FabTest.EquippedCountersAndFrozenAlly
