module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoClockAndBellonaSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVO

private def attack : CardDef :=
  { id := ⟨"Clock test attack"⟩
    front := {
      name := "Clock test attack"
      types := [.action]
      subtypes := [.attack]
      supertypes := [.class_ .mechanologist]
      power := some 4
      cost := some { actionPoints := 1 } } }

private def pitchCard (name : String) (color : ColorStrip) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], color := some color } }

private def yellow := pitchCard "Bellona yellow card" .yellow
private def blue := pitchCard "Bellona blue card" .blue
private def red := pitchCard "Bellona red draw" .red
private def weapon := FabCards.TCC.TCC_002

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[EVO_074_R, EVO_247, EVO_072_Y, attack, yellow, blue, red, weapon]⟩,
    active := some payer, phase := .actionPhase, turn := 5,
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 12 }

private def hitClock (number : Nat) (remove : Bool) : Option Bool := do
  let (s, clock) ← placeCard board payer .permanent EVO_074_R
  let (s, own) ← placeCard s payer .permanent EVO_072_Y
  let (s, other) ← placeCard s opponent .permanent EVO_072_Y
  let (s, played) ← placeInHand s payer attack
  let defending ← runActions s (⟨.player payer, .playCard played⟩ :: passBoth ++ passBoth)
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let prepared := if remove then (destroyObject hit clock).1 else hit
  let choice ← resolveSingleTrigger prepared
  let select (state : GameState) (ids : List ObjId) (confirm : Bool) : Option GameState := do
    let .chooseModal player _ _ _ options _ :: _ := state.pending | none
    let index ← options.idxOf? (.prim (.destroyItemsForDamage (.seated opponent) ids confirm))
    runActions state [⟨.player player, .pickMode index⟩]
  let first ← if number == 0 then some choice else select choice [own] false
  let settled ← if number == 2 then select first [own, other] false else
    select first (if number == 1 then [own] else []) true
  let damage := number + if remove then 0 else 1
  return hit.lifeOf opponent == 26 && settled.lifeOf opponent == 26 - Int.ofNat damage &&
    (settled.locate clock).isNone && (settled.locate own).isNone == (number ≥ 1) &&
    (settled.locate other).isNone == (number == 2)

#guard (List.range 3).all fun count => [false, true].all fun remove => hitClock count remove == some true

private def clockUpkeep (loaded pay remove : Bool) : Option Bool := do
  let (s, clock) ← placeCard board payer .permanent EVO_074_R
  let ready := if loaded then updateSingleObject s clock (·.addCounterVal .steam 1) else s
  let (start, _) ← (advance 64 { ready with pending := [.startPhaseWork payer, .priority payer 0] } []).toOption
  let [trigger] := start.pendingTriggers | none
  let running := if remove then (destroyObject start clock).1 else start
  let resolving ← runActions running [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  let settled ← if loaded && !remove then
    runActions resolving [⟨.player payer, .pickMode (if pay then 0 else 1)⟩] else some resolving
  let stays := loaded && pay && !remove
  return (settled.locate clock).isSome == stays &&
    settled.lifeOf payer == (if stays then 30 else 29) &&
    ((settled.obj? clock).map (·.counterCount .steam)).getD 0 == 0

#guard [false, true].all fun loaded => [false, true].all fun pay =>
  [false, true].all fun remove => clockUpkeep loaded pay remove == some true

private def bellona (weaponAttack : Bool) (chosen : Option ColorStrip) : Option Bool := do
  let (s, gear) ← placeCard board payer .head EVO_247
  let (s, attacking) ← placeCard s payer (if weaponAttack then .weapon else .hand)
    (if weaponAttack then weapon else attack)
  let (s, first) ← placeInHand s payer yellow
  let (s, second) ← placeInHand s payer blue
  let (s, _) ← placeCard s payer .deck red
  let used ← runActions s (⟨.player payer, .activateAbility gear 0⟩ :: passBoth)
  let attackAction : Action := ⟨.player payer, if weaponAttack then .attackWeapon attacking else .playCard attacking⟩
  let attacked ← runActions used (attackAction :: passBoth)
  let choice ← resolveSingleTrigger attacked
  let selection := chosen.map fun color => if color == .yellow then first else second
  let selected ← runActions choice (selection.toList.map (fun id => ⟨.player payer, .pickShuffleCard (some id)⟩))
  let (settled, events) ← (step 64 selected ⟨.player payer, .pickShuffleCard none⟩).toOption
  let soul := settled.zone (.player payer .soul)
  return used.locate gear == none && (used.poolOf payer).actionPoints == 4 &&
    soul.length == (if chosen.isSome then 1 else 0) &&
    settled.chargedThisTurn.contains payer == chosen.isSome &&
    soul.all (fun id => events.contains (.charged payer id) &&
      (settled.cardDefOf? id).any (fun card => card.front.color == chosen)) &&
    (settled.zone (.player payer .deck)).isEmpty == (chosen == some .yellow)

#guard [false, true].all fun weaponAttack =>
  [none, some .blue, some .yellow].all fun color => bellona weaponAttack color == some true

end FabTest.EvoClockAndBellonaSimulations
