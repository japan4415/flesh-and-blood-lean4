module

import FabCards.PEN
import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.DynasticDiadem

open Fab FabCards FabTest.CruSimulationFixtures

private def diadem := PEN.PEN_252
private def fealty := HNT.HNT_167

private def resolve (s : GameState) (controller : PlayerId) (source : ObjId) (body : Effect) :
    Option (GameState × List Event) :=
  (advance 64 { s with pending := [.run controller source false [] [body], .priority payer 0] } []).toOption

private def checks : Option Bool := do
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[diadem, fealty]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent] }
  let s := (initial.setLife payer 20).setLife opponent 20
  let (s, gear) ← placeCard s payer .head diadem
  let ready := createTokens s payer fealty.id 3
  let [target, _, _] := ready.zone (.player payer .permanent) | none
  let single := Effect.prim (.destroy (.declared target))
  let (shielded, events) ← resolve ready opponent gear single
  let (removed, _) ← resolve ready payer gear single
  let both : CardFilter := { nameIn := ["Dynastic Diadem", "Fealty"] }
  let (withoutDiadem, first) ← resolve ready opponent gear (.prim (.destroyCards (.seated payer) (.permanents both)))
  let (after, second) ← resolve withoutDiadem opponent gear single
  return diadem.wfBool && (ready.characteristics gear).any (fun face => face.defense == some 2) &&
    !(events.contains (.destroyed target)) && (shielded.obj? target).isSome &&
    (removed.obj? target).isNone && (removed.characteristics gear).any (fun face => face.defense == some 1) &&
    first.contains (.destroyed gear) && (withoutDiadem.obj? target).isSome &&
    second.contains (.destroyed target) && (after.obj? target).isNone

#guard checks == some true

end FabTest.DynasticDiadem
