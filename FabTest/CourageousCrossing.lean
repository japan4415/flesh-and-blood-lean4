module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.CourageousCrossing

open Fab FabCards FabTest.CruSimulationFixtures

private def trap := PEN.PEN_086_B

private def weapon : CardDef := {
  id := ⟨"Crossing weapon"⟩
  front := {
    name := "Fixture Sword", types := [.weapon], subtypes := [.sword, .oneHanded]
    power := some 2, abilities := [WTR.weaponAttackAbility 1] } }

private def item : CardDef := {
  id := ⟨"Crossing item"⟩
  front := { name := "Fixture Item", types := [.action], subtypes := [.item] } }

private def ready : GameState :=
  let s : GameState := {
    config := .ccDuel, active := some payer, turn := 4, phase := .actionPhase
    pending := [.priority payer 0], turnOrder := [payer, opponent]
    cards := ⟨[trap, weapon, item, DTD.DTD_232]⟩ }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def playCreatesCourage : Option Bool := do
  let (s, card) ← placeInHand ready payer trap
  let finished ← runActions s ([act (.playCard card), act (.pickHeroTarget opponent)] ++ passBoth)
  let [courage] := finished.zone (.player opponent .permanent) | none
  return trap.wfBool && (finished.cardDefOf? courage).any (·.id == DTD.DTD_232.id) &&
    (finished.poolOf payer).actionPoints == 1

private def defendRemovesCounter (powered bypass : Bool) : Option Bool := do
  let (s, sword) ← placeCard ready payer .weapon weapon
  let s := if powered then updateSingleObject s sword (·.addCounterVal .plusOnePower 1) else s
  let (s, card) ← placeInHand s opponent trap
  let (s, empty) ← placeCard s opponent .permanent item
  let (s, filled) ← placeCard s payer .permanent item
  let s := updateSingleObject s filled (·.addCounterVal .plusOnePower 2)
  let attacking ← runActions s (act (.attackWeapon sword) :: passBoth ++ passBoth)
  let defending ← runActions attacking [defend (.defendCard card), defend .defendDone]
  if !powered then return defending.pendingTriggers.isEmpty
  else
    let [trigger] := defending.pendingTriggers | none
    let selecting ← runActions defending [act (.pickTriggerStart opponent)]
    let action (target : ObjId) := defend (.pickTrigger trigger.id none (some target))
    let eligible := (legalActions selecting).contains (action empty)
    let (stacked, events) ← (step 64 selecting (action filled)).toOption
    let [layer] := stacked.zone .stack | none
    let before := if bypass then (destroyObject stacked filled).1 else stacked
    let finished ← runActions before passBoth
    return eligible && events.contains (.targetedPermanent layer filled) &&
      (finished.obj? filled).map (·.counterCount .plusOnePower) == (if bypass then none else some 1)

#guard playCreatesCourage == some true
#guard defendRemovesCounter false false == some true
#guard defendRemovesCounter true false == some true
#guard defendRemovesCounter true true == some true

end FabTest.CourageousCrossing
