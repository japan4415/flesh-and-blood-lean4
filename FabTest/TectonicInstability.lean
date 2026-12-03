module

import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.TectonicInstability

open Fab FabCards FabTest.CruSimulationFixtures
open FabCards.MPG

private def third : PlayerId := ⟨2⟩
private def seats := [payer, opponent, third]

private def fixture (name : String) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action] } }

private def oldArsenal := fixture "Tectonic arsenal fixture"
private def deckTop := fixture "Tectonic draw fixture"

private def suppress : CardDef := {
  id := ⟨"Tectonic draw replacement fixture"⟩
  front := {
    name := "Tectonic draw replacement fixture", types := [.action], subtypes := [.aura]
    abilities := [.static_ none .self_ (.reduceOpposingActionPhaseDraw 1)] } }

private def board : GameState :=
  let s : GameState := {
    config := { format := .upf, mode := .upf 3 }
    cards := ⟨[MPG_046_B, oldArsenal, deckTop, suppress, WTR.WTR_075]⟩
    active := some payer, turn := 4, turnOrder := seats
    phase := .actionPhase, pending := [.priority payer 0], drewCardThisTurn := [payer, third] }
  (seats.foldl (fun state player => state.setLife player 20) s).setPool payer { actionPoints := 1 }

private def act (player : PlayerId) (kind : ActionKind) : Action := ⟨.player player, kind⟩
private def confirm (player : PlayerId) (id : ObjId) : List Action :=
  [act player (.pickShuffleCard (some id)), act player (.pickShuffleCard none)]

private def scenario (replaceDraw : Bool) : Option Bool := do
  let (s, cast) ← placeInHand board payer MPG_046_B
  let (s, ours) ← placeCard s payer .arsenal oldArsenal
  let (s, theirs) ← placeCard s opponent .arsenal oldArsenal
  let (s, _) ← placeCard s payer .deck deckTop
  let (s, _) ← placeCard s opponent .deck deckTop
  let (s, _) ← if replaceDraw then placeCard s payer .permanent suppress else some (s, ⟨0⟩)
  let choosing ← runActions s (act payer (.playCard cast) :: seats.map (act · .pass))
  let second ← runActions choosing (confirm payer ours)
  let finished ← runActions second (confirm opponent theirs)
  let surges := finished.visibleControlledPermanentCount payer { types := [.token], nameIn := ["Seismic Surge"] }
  let popped (state : GameState) (player : PlayerId) :=
    state.zone (.player player .arsenal)
  return MPG_046_B.wfBool && popped second payer == [ours] && popped second opponent == [theirs] &&
    popped finished payer == [] && popped finished opponent == [] &&
    (finished.zone (.player payer .hand)).length == 1 &&
    (finished.zone (.player opponent .hand)).length == (if replaceDraw then 0 else 1) &&
    (finished.zone (.player third .hand)).isEmpty &&
    (finished.zone (.player payer .deck)).length == 1 &&
    (finished.zone (.player opponent .deck)).length == (if replaceDraw then 2 else 1) &&
    surges == (if replaceDraw then 1 else 2)

#guard [false, true].all fun replaced => scenario replaced == some true

end FabTest.TectonicInstability
