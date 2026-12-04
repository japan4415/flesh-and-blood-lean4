module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.UprThaw

open Fab FabCards FabTest.CruSimulationFixtures

private def affliction : CardDef :=
  { id := ⟨"Thaw Ice Affliction"⟩, front := {
    name := "Thaw Ice Affliction", types := [.action], subtypes := [.aura, .affliction],
    supertypes := [.talent .ice] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (mode : Nat) (accept : Bool) : Option Bool := do
  let thaw := UPR.UPR_086_R
  let frostbite := ELE.ELE_111
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[thaw, frostbite, affliction]⟩,
    active := some payer, turn := 3, phase := .startPhase, turnOrder := [payer, opponent],
    pending := [.startPhaseWork payer, .actionPhaseStart payer] }
  let board := (setup.setLife payer 30).setLife opponent 30
  let (board, source) ← placeCard board payer .graveyard thaw
  let (board, ice) ← placeCard board opponent .permanent affliction
  let (board, hidden) ← placeCard board opponent .arsenal thaw
  let board := updateSingleObject board hidden (fun card => { card with faceDown := true })
  let (board, token) ← addObject board (.player payer .permanent) {
    kind := .token frostbite.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let frozen := freezeObjects (freezeObjects board opponent token [hidden]) opponent ice [hidden]
  let (started, _) ← (advance 64 frozen []).toOption
  let [trigger] := started.pendingTriggers | none
  let offered ← runActions started [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let selected ← runActions offered [act (.pickMode mode)]
  let target := if mode == 0 then token else if mode == 1 then ice else hidden
  let choices := (legalFrameActions selected).map (·.kind)
  let (may, events) ← (step 64 selected (act (.pickObjectTarget target))).toOption
  let result ← runActions may [act (.pickMay accept)]
  return thaw.wfBool && selected.zone .stack == [] && choices == [.pickObjectTarget target] &&
    !(events.any fun event => match event with | .revealed .. => true | _ => false) &&
    (result.zone (.player payer .banished)).length == (if accept then 1 else 0) &&
    (result.locate source).isNone == accept && (result.locate token).isNone == (accept && mode == 0) &&
    (result.locate ice).isNone == (accept && mode == 1) &&
    result.isFrozen hidden == !(accept && mode == 2) &&
    (result.obj? hidden).any (·.faceDown)

#guard scenario 0 true == some true
#guard scenario 1 true == some true
#guard scenario 2 true == some true
#guard scenario 2 false == some true

end FabTest.UprThaw
