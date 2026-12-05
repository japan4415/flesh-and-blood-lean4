module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.HavocWrap

open Fab FabCards FabTest.CruSimulationFixtures

private def wrap := PEN.PEN_275
private def action : CardDef := {
  id := ⟨"Havoc Paid Card"⟩, front := {
    name := "Fixture Paid Card", types := [.instant], cost := some { resources := 2 } } }

private def checks : Option Bool := do
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[wrap, action]⟩, active := some payer, turn := 3,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((setup.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }
  let (s, gear) ← placeCard s payer .chest wrap
  let tapped ← runActions s (⟨.player payer, .activateAbility gear 0⟩ :: passBoth)
  let (cleaned, _) ← microStep { tapped with pending := [.endTurnCleanup payer] }
  let next := { cleaned with active := some payer, turn := 5, pending := [.startPhaseWork payer] }
  let (triggering, _) ← (advance 64 next []).toOption
  let [trigger] := triggering.pendingTriggers | none
  let destroyed ← runActions triggering [
    ⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  let untapped := updateSingleObject tapped gear (fun object => { object with tapped := false })
  return wrap.wfBool && (modifiedCardPlayCost s payer action).resources == 2 &&
    (tapped.obj? gear).any (·.tapped) && (tapped.poolOf payer).actionPoints == 1 &&
    (modifiedCardPlayCost tapped payer action).resources == 1 &&
    (modifiedCardPlayCost tapped opponent action).resources == 1 &&
    (cleaned.obj? gear).any (·.tapped) && (destroyed.obj? gear).isNone &&
    (modifiedCardPlayCost untapped opponent action).resources == 2

#guard checks == some true

end FabTest.HavocWrap
