module

import FabCards.DYN
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.AimRestrictions

open Fab FabCards FabTest.CruSimulationFixtures

private def undertaken := OUT.OUT_101_R
private def immobilizing := DYN.DYN_154_R
private def witnesses := DYN.DYN_120_R
private def bow := DYN.DYN_151
private def weapon := WTR.WTR_040
private def pitched := [WTR.WTR_203_R, WTR.WTR_204_Y, WTR.WTR_205_B]
private def simpleAction : CardDef :=
  { id := ⟨"fixture-immobilizing-other-action"⟩
    front := { name := "Fixture other action", types := [.action], cost := some { actionPoints := 1 } } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel
    cards := ⟨[undertaken, immobilizing, witnesses, bow, weapon, simpleAction, EVR.EVR_195] ++ pitched⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  let assets : AssetPool := { resources := 12, actionPoints := 5 }
  (((s.setLife payer 30).setLife opponent 30).setPool payer assets).setPool opponent assets

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def dealHit (s : GameState) (card : CardDef) (aimed : Bool) (arrow : Bool) : Option GameState := do
  let (s, _) ← if arrow then placeCard s payer .weapon bow else some (s, ⟨0⟩)
  let (s, id) ← placeCard s payer (if arrow then .arsenal else .hand) card
  let s := if aimed then updateSingleObject s id (·.addCounterVal .aim 1) else s
  runActions s (act (.playCard id) :: passBoth ++ passBoth ++ [other .defendDone] ++ passBoth ++ passBoth)

private def addPitchCards : List CardDef → GameState → Option (GameState × List ObjId)
  | [], s => some (s, [])
  | card :: remaining, s => do
    let (s, id) ← placeInHand s opponent card
    let (s, others) ← addPitchCards remaining s
    return (s, id :: others)

private def denyPitch (selection : Nat) (aimed : Bool) : Option Bool := do
  let (s, ids) ← addPitchCards pitched board
  let hit ← dealHit s undertaken aimed true
  let offered ← if aimed then resolveSingleTrigger hit else some hit
  let settled ← if aimed then runActions offered [act (.pickMode selection)] else some offered
  let inOpponentsTurn := ({ settled with active := some opponent }).startTurnEffects
  let afterOurTurn := ({ settled with active := some payer }).startTurnEffects
  return hit.pendingTriggers.length == (if aimed then 1 else 0) &&
    ids.zipIdx.all (fun (id, ix) =>
      canPitchCard inOpponentsTurn opponent id == !(aimed && ix == selection) &&
      canPitchCard afterOurTurn opponent id)

#guard undertaken.front.wfBool && (List.range 3).all fun index =>
  [true, false].all fun aimed => denyPitch index aimed == some true

private def stopActions (aimed : Bool) : Option Bool := do
  let (s, attackId) ← placeInHand board opponent WTR.WTR_203_R
  let (s, actionId) ← placeInHand s opponent simpleAction
  let (s, weaponId) ← placeCard s opponent .weapon weapon
  let hit ← dealHit s immobilizing aimed true
  let applied ← if aimed then resolveSingleTrigger hit else some hit
  let next := { applied with
    active := some opponent, combat := none, turn := 5
    phase := .startPhase, pending := [.actionPhaseStart opponent] }
  let (started, _) ← (advance 64 next []).toOption
  let afterAttack := { started with attackActionCardsPlayedThisTurn := [opponent] }
  let afterAction := { started with nonAttackActionsThisTurn := [opponent] }
  let expired := { started with turn := 6, activeEffects := started.activeEffects.filter (·.duration != .thisActionPhase) }
  return hit.pendingTriggers.length == (if aimed then 1 else 0) &&
    canPlayCard started opponent attackId && canPlayCard started opponent actionId &&
    canPlayCard afterAttack opponent attackId == !aimed && canPlayCard afterAttack opponent actionId &&
    canPlayCard afterAction opponent attackId && canPlayCard afterAction opponent actionId == !aimed &&
    canAttackWithWeapon afterAttack opponent weaponId &&
    canPlayCard expired opponent attackId && canPlayCard expired opponent actionId

#guard immobilizing.front.wfBool && [true, false].all fun aimed => stopActions aimed == some true

private def noWitnesses (sendArsenal : Bool) : Option Bool := do
  let (s, top) ← placeCard board opponent .deck WTR.WTR_203_R
  let (s, arsenalId) ← placeCard s opponent .arsenal WTR.WTR_203_R
  let s := updateSingleObject s arsenalId (fun card => { card with faceDown := true })
  let hit ← dealHit s witnesses false false
  let suspended ← resolveSingleTrigger hit
  let (resolved, events) ← (step 64 suspended (act (.pickMode (if sendArsenal then 1 else 0)))).toOption
  let banishes := events.filter fun
    | .banished owner _ false (some player) => owner == opponent && player == payer
    | _ => false
  return suspended.zone (.player opponent .deck) == [top] &&
    suspended.zone (.player opponent .arsenal) == [arsenalId] &&
    (resolved.zone (.player opponent .deck)).isEmpty &&
    (resolved.zone (.player opponent .arsenal)).isEmpty == sendArsenal &&
    banishes.length == (if sendArsenal then 2 else 1) &&
    resolved.pendingTriggers.length == banishes.length

#guard witnesses.front.wfBool && [true, false].all fun send => noWitnesses send == some true

end FabTest.AimRestrictions
