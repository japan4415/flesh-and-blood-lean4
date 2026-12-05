module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.Oscilio

open Fab FabCards FabTest.CruSimulationFixtures

private def instant : CardFace := { name := "Fixture Instant", types := [.instant], cost := some {} }
private def action : CardFace := { name := "Fixture Action", types := [.action], cost := some { actionPoints := 1 } }
private def split : CardDef := {
  id := ⟨"Oscilio Split"⟩, front := { action with keywords := [.meld] }, splitRight := some instant }
private def plain : CardDef := { id := ⟨"Oscilio Plain"⟩, front := action }
private def ponder := DYN.DYN_244
private def flow := OMN.OMN_203
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def settle (hero : CardDef) (discard : Option CardDef) : Option (GameState × Option ObjId) := do
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[hero, plain, split, flow, ponder]⟩, active := some payer, turn := 5
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((setup.setLife payer 30).setLife opponent 30).setPool payer { resources := 1, actionPoints := 1 }
  let (s, source) ← placeCard s payer .hero hero
  let two := createTokens s payer flow.id 2
  let [paid, _] := two.zone (.player payer .permanent) | none
  let (ready, selected) ← match discard with
    | none => some (two, none)
    | some card => (placeInHand two payer card).map (fun (state, id) => (state, some id))
  let preparing ← runActions ready [act (.activateAbility source 0), act (.pickObjectTarget paid)]
  let choosing ← runActions preparing passBoth
  let done ← match selected with
    | some card => runActions choosing [act (.pickDiscardCard card)]
    | none => some choosing
  if done.locate paid == none && (done.obj? source).any (·.tapped) && (done.poolOf payer).resources == 0 &&
      (done.zone (.player payer .permanent)).any (fun id => (done.cardDefOf? id).any (·.id == ponder.id)) then
    return (done, (done.zone (.player payer .graveyard)).head?)
  else none

private def bothFaces : Option Bool := do
  let (done, some id) ← settle OMN.OMN_094 (some split) | none
  let offTurn := { done with active := some opponent }
  let expired := done.finishTurnEffects
  let played ← runActions done [act (.playCard id false .right)]
  return canPlayCard done payer id false .left && canPlayCard done payer id false .right &&
    canPlayCard done payer id false .both && canPlayCard offTurn payer id false .right &&
    !canPlayCard offTurn payer id false .left && !canPlayCard expired payer id false .right &&
    (played.zone (.player payer .graveyard)).isEmpty && !(played.zone .stack).isEmpty

private def independentPonder : Option Bool := do
  let (ordinary, some card) ← settle OMN.OMN_095 (some plain) | none
  let (_, discarded) ← settle OMN.OMN_095 none
  return !canPlayCard ordinary payer card && discarded.isNone

#guard [OMN.OMN_094, OMN.OMN_095].all CardDef.wfBool
#guard bothFaces == some true
#guard independentPonder == some true

end FabTest.Oscilio
