module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.SigilOfTheMuse

open Fab FabCards FabTest.CruSimulationFixtures

private def muse := IAR.IAR_249_R
private def ponder := DYN.DYN_244

private def card : CardDef := {
  id := ⟨"Sigil of the Muse draw fixture"⟩
  front := { name := "Fixture Card", types := [.action] } }

private def reduceDraw : CardDef := {
  id := ⟨"Sigil of the Muse reduction fixture"⟩
  front := {
    name := "Fixture Draw Reduction", types := [.action], subtypes := [.aura]
    abilities := [.static_ none .self_ (.reduceOpposingActionPhaseDraw 1)] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[muse, ponder, card, reduceDraw]⟩, active := some payer, turn := 4
    phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def ready (player : PlayerId) : Option (GameState × ObjId) := do
  let (s, held) ← placeInHand board payer muse
  let placed ← runActions s (⟨.player payer, .playCard held⟩ :: passBoth)
  let source ← (placed.zone (.player payer .permanent)).head?
  let stocked ← (List.range 3).foldlM (fun state _ => (placeCard state player .deck card).map Prod.fst) placed
  return (stocked, source)

private def draw (s : GameState) (target : PlayerId) (source : ObjId) : Option GameState :=
  let instruction := Frame.run payer source false [] [.prim (.draw (.seated target) (.const 3))]
  ((advance 64 { s with pending := [instruction, .priority payer 0] } []).toOption).map Prod.fst

private def batch (target : PlayerId) (duringAction : Bool) : Option Bool := do
  let (s, source) ← ready target
  let changed := { s with phase := if duringAction then .actionPhase else .endPhase }
  let finished ← draw changed target source
  return muse.wfBool && controlledPermanentCount finished payer muse.id == 1 &&
    (finished.zone (.player target .hand)).length == (if duringAction then 0 else 3) &&
    controlledPermanentCount finished target ponder.id == (if duringAction then 3 else 0) &&
    finished.drewCardThisTurn.contains target == !duringAction

private def replacements (reduceFirst : Bool) : Option Bool := do
  let (s, sigil) ← ready opponent
  let (s, reducer) ← placeCard s payer .permanent reduceDraw
  let waiting ← draw s opponent sigil
  let .chooseModal chooser _ _ _ options _ :: _ := waiting.pending | none
  let chosen := if reduceFirst then reducer else sigil
  let index ← options.findIdx? fun
    | .prim (.finishDraw request) => request.chosen == some chosen
    | _ => false
  let finished ← runActions waiting [⟨.player opponent, .pickMode index⟩]
  return chooser == opponent &&
    controlledPermanentCount finished opponent ponder.id == (if reduceFirst then 2 else 3) &&
    finished.locate reducer == (if reduceFirst then none else some (.player payer .permanent))

private def expiry (alreadyGone : Bool) : Option Bool := do
  let (s, source) ← ready payer
  let starting := { s with
    phase := .startPhase, turn := 6, pending := [.actionPhaseStart payer] }
  let (queued, _) ← (advance 64 starting []).toOption
  let before := if alreadyGone then (destroyObject queued source).1 else queued
  let finished ← resolveSingleTrigger before
  return controlledPermanentCount finished payer muse.id == 0 &&
    controlledPermanentCount finished payer ponder.id == 1

private def flickDagger : CardDef := {
  id := ⟨"Sigil of the Muse Dagger fixture"⟩
  front := { name := "Fixture Dagger", types := [.weapon], subtypes := [.dagger, .oneHanded], power := some 1 } }

private def fromFlick (withPrevention : Bool) : Option Bool := do
  let (s, _) ← ready payer
  let s := { s with cards := ⟨flickDagger :: s.cards.cards⟩ }
  let (s, weapon) ← placeCard s payer .weapon flickDagger
  let s := if withPrevention then
      (execPrim s opponent weapon [] (.preventDamageOnce .controller (.const 1) (some .physical))).1
    else s
  let effect := Effect.prim (.flickDagger (.declared weapon) (.seated opponent) true .drawAndDestroy)
  let (finished, _) ← (advance 64 { s with pending := [.run payer weapon false [] [effect], .priority payer 0] } []).toOption
  return controlledPermanentCount finished payer ponder.id == (if withPrevention then 0 else 1) &&
    (finished.zone (.player payer .hand)).isEmpty && (finished.locate weapon).isNone &&
    finished.lifeOf opponent == (if withPrevention then 30 else 29)

#guard fromFlick false == some true
#guard fromFlick true == some true
#guard [payer, opponent].all fun player => batch player true == some true && batch player false == some true
#guard replacements true == some true
#guard replacements false == some true
#guard expiry false == some true
#guard expiry true == some true

end FabTest.SigilOfTheMuse
