module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoStasisSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVO

private def armor : CardDef :=
  { id := ⟨"Stasis test equipment"⟩
    front := {
      name := "Stasis test equipment"
      types := [.equipment]
      defense := some 2
      abilities := [.activated .instant false {} [] none false { body := .prim (.gainResource .controller (.const 1)) }] } }

private def attack : CardDef :=
  { id := ⟨"Stasis test attack"⟩
    front := {
      name := "Stasis test attack"
      types := [.action]
      subtypes := [.attack]
      power := some 4
      cost := some { actionPoints := 1 } } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[EVO_073_B, armor, attack]⟩, active := some payer, phase := .actionPhase,
    turn := 5, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 10 }

private def lockTrigger (state : GameState) (target : ObjId) : Option GameState := do
  let [trigger] := state.pendingTriggers | none
  runActions state [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id none (some target)⟩]

private def enter (s : GameState) : Option GameState := do
  let (withCell, id) ← placeInHand s payer EVO_073_B
  runActions withCell (⟨.player payer, .playCard id⟩ :: passBoth)

private def locksEquipment (ownTarget : Bool) : Option Bool := do
  let (s, opposing) ← placeCard board opponent .head armor
  let (s, own) ← placeCard s payer .head armor
  let entering ← enter s
  let [trigger] := entering.pendingTriggers | none
  let target := if ownTarget then own else opposing
  let controller := if ownTarget then payer else opponent
  let other := if ownTarget then opposing else own
  let stacked ← lockTrigger entering target
  let resolved ← runActions stacked passBoth
  let swapped := updateSingleObject resolved target (fun o => { o with controller := if ownTarget then opponent else payer })
  let currentEnd := swapped.finishTurnEffects
  let opponentEnd := ({ currentEnd with active := some (if ownTarget then opponent else payer), turn := 6 } : GameState).finishTurnEffects
  let controllerEnd := ({ opponentEnd with active := some controller, turn := 7 } : GameState).finishTurnEffects
  let usable (s : GameState) (id : ObjId) :=
    (s.characteristics id).any (fun chars => !s.equipmentActivationsDisabled id chars)
  let available (s : GameState) :=
    (legalActions { s with pending := [.priority controller 0] }).contains
      ⟨.player controller, .activateAbility target 0⟩
  let removed := (destroyObject stacked target).1
  let fizzled ← runActions removed passBoth
  return (trigger.targetChoices entering).contains (none, some own) &&
    (trigger.targetChoices entering).contains (none, some opposing) &&
    available entering && !available resolved &&
    !usable resolved target && usable resolved other && !usable swapped target &&
    !usable currentEnd target && !usable opponentEnd target && usable controllerEnd target &&
    !(fizzled.hasObjectRestriction target .disableEquipmentActivations)

#guard [false, true].all fun own => locksEquipment own == some true

private def leavesAndPreventsDefense : Option Bool := do
  let (s, own) ← placeCard board payer .head armor
  let (s, leaveTarget) ← placeCard s opponent .head armor
  let (s, blocker) ← placeCard s opponent .arms armor
  let entering ← enter s
  let [cell] := entering.zone (.player payer .permanent) | none
  let onEnter ← lockTrigger entering own
  let ready ← runActions onEnter passBoth
  let paid ← runActions ready [⟨.player payer, .activateAbility cell 2⟩]
  let onLeave ← lockTrigger paid leaveTarget
  let leaveResolved ← runActions onLeave passBoth
  let choice ← runActions leaveResolved passBoth
  let .chooseModal player _ _ _ options _ :: _ := choice.pending | none
  let index ← options.idxOf? (.prim (.preventEquipmentDefense (some blocker)))
  let prevented ← runActions choice [⟨.player player, .pickMode index⟩]
  let (s, attacking) ← placeInHand prevented payer attack
  let defending ← runActions s (⟨.player payer, .playCard attacking⟩ :: passBoth ++ passBoth)
  return (paid.locate cell).isNone &&
    ((paid.zone (.player payer .deck)).getLast?.bind paid.cardDefOf?).any (·.id == EVO_073_B.id) &&
    (prevented.poolOf payer).actionPoints == (ready.poolOf payer).actionPoints &&
    leaveResolved.hasObjectRestriction leaveTarget .disableEquipmentActivations &&
    !(legalActions defending).contains ⟨.player opponent, .defendCard blocker⟩ &&
    (legalActions defending).contains ⟨.player opponent, .defendCard leaveTarget⟩ &&
    !prevented.finishTurnEffects.hasObjectRestriction blocker .preventDefending

#guard leavesAndPreventsDefense == some true

end FabTest.EvoStasisSimulations
