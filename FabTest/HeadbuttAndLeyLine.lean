module

import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.HeadbuttAndLeyLine

open Fab FabCards FabTest.CruSimulationFixtures
open FabCards.MPG

private def armor (name : String) (slot : Subtype) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.equipment], subtypes := [slot], defense := some 1 } }

private def head := armor "Headbutt head fixture" .head
private def arms := armor "Headbutt arms fixture" .arms

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel
    cards := ⟨[MPG_013_B, MPG_016_B, WTR.WTR_075, head, arms]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent]
    phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 2, resources := 5 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def headbutt : Option Bool := do
  let (s, cast) ← placeInHand board payer MPG_016_B
  let (s, ours) ← placeCard s payer .head head
  let (s, theirs) ← placeCard s opponent .head head
  let (s, wrongSlot) ← placeCard s opponent .arms arms
  let (s, unequipped) ← placeCard s opponent .permanent head
  let ready ← runActions s (act (.playCard cast) :: passBoth ++ passBoth)
  let link ← ready.combat.bind CombatChain.activeLink?
  let noOpponentHead := (destroyObject ready theirs).1
  let neither := (destroyObject noOpponentHead ours).1
  let hit ← runActions ready (defAct (.defendCard theirs) :: defAct .defendDone :: passBoth ++ passBoth)
  let crushLink ← hit.combat.bind CombatChain.activeLink?
  let [defendingHead] := crushLink.defending | none
  let resolved ← resolveSingleTrigger hit
  return MPG_016_B.wfBool && linkAttackPower ready link == 6 &&
    linkAttackPower noOpponentHead link == 7 && linkAttackPower neither link == 6 &&
    (legalActions ready).contains (defAct (.defendCard theirs)) &&
    !(legalActions ready).contains (defAct (.defendCard wrongSlot)) && hit.lifeOf opponent == 20 &&
    (resolved.locate defendingHead).isNone && (resolved.locate unequipped).isSome &&
    (resolved.locate wrongSlot).isSome

#guard headbutt == some true

private def surgeCount (s : GameState) : Nat :=
  s.visibleControlledPermanentCount payer { types := [.token], nameIn := ["Seismic Surge"] }

private def damage (s : GameState) (player target : PlayerId) : Option GameState :=
  let effect := Effect.prim (.dealDamage .generic (.seated target) (.const 1))
  ((advance 64 { s with pending := .run player ⟨100⟩ false [] [effect] :: .flushTriggers :: s.pending } []).toOption).map Prod.fst

private def leyLine : Option Bool := do
  let (s, cast) ← placeInHand board payer MPG_013_B
  let entered ← runActions s (act (.playCard cast) :: passBoth)
  let [source] := entered.zone (.player payer .permanent) | none
  let first ← resolveSingleTrigger entered
  let received ← damage first opponent payer
  let dealt ← damage received payer opponent
  let second ← resolveSingleTrigger dealt
  let destroySurges (state : GameState) := (state.zone (.player payer .permanent)).foldl
    (fun current id => if id == source then current else (destroyObject current id).1) state
  let endPhase (state : GameState) : Option GameState := do
    let (queued, _) ← (advance 96 { state with pending := [.endPhaseStart payer] } []).toOption
    let [trigger] := queued.pendingTriggers | none
    runActions queued [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let retained ← endPhase second
  let destroyed ← endPhase (destroySurges second)
  return MPG_013_B.wfBool && surgeCount first == 1 && surgeCount received == 1 &&
    received.pendingTriggers.isEmpty && surgeCount second == 2 &&
    (retained.locate source).isSome && (destroyed.locate source).isNone

#guard leyLine == some true

end FabTest.HeadbuttAndLeyLine
