module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.TomeOfImperialFlame

open Fab FabCards FabTest.CruSimulationFixtures

private def tome := EVO.EVO_245_R

private def hero (royal : Bool) : CardDef := {
  id := ⟨if royal then "Tome Royal test hero" else "Tome test hero"⟩
  front := {
    name := "Test Hero", types := [.hero], life := some 30,
    supertypes := if royal then [.talent .royal] else [] } }

private def red : CardDef := {
  id := ⟨"Tome fixture red"⟩
  front := {
    name := "Red Card", types := [.action], color := some .red, pitch := some 1,
    abilities := [.triggered .onPitch false none none {
      body := .prim (.gainLife .controller (.const 1)) }] } }

private def blue : CardDef := {
  id := ⟨"Tome fixture blue"⟩
  front := { name := "Blue Card", types := [.action], color := some .blue, pitch := some 3 } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (royal accept : Bool) : Option Bool := do
  let state : GameState := {
    config := .ccDuel, cards := ⟨[tome, hero royal, red, blue]⟩,
    turn := 4, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((state.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, _) ← placeCard s payer .hero (hero royal)
  let (s, card) ← placeInHand s payer tome
  let (s, oldRed) ← placeInHand s payer red
  let (s, _) ← placeCard s payer .deck red
  let (s, _) ← placeCard s payer .deck blue
  let first ← runActions s (act (.playCard card) :: passBoth)
  let finished ← if royal then do
    let choosing ← runActions first [act (.pickMode (if accept then 0 else 1))]
    if !accept then some choosing else do
      let .chooseModal _ _ _ _ options _ :: _ := choosing.pending | none
      let chosen ← options.findIdx? fun
        | .prim (.banishedCardEffect (.pitchOrBanishHand _ _ (.select [id]))) => id == oldRed
        | _ => false
      runActions choosing [act (.pickMode chosen)]
    else some first
  let pitched := royal && accept
  return tome.wfBool && (finished.poolOf payer).actionPoints == 1 &&
    (finished.poolOf payer).resources == (if pitched then 2 else 0) &&
    (finished.zone (.player payer .pitch)).length == (if pitched then 2 else 0) &&
    (finished.zone (.player payer .hand)).length == (if pitched then 1 else 0) &&
    (finished.zone (.player payer .banished)).length == (if pitched then 0 else if royal then 3 else 2) &&
    finished.pendingTriggers.length == (if pitched then 2 else 0)

#guard scenario true true == some true
#guard scenario true false == some true
#guard scenario false false == some true

end FabTest.TomeOfImperialFlame
