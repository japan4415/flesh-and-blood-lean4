module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.IarBridgeOfDamnation

open Fab FabTest.CruSimulationFixtures

private def upkeep (active : PlayerId) (hasPayment keep : Bool) : Option Bool := do
  let bridge := FabCards.IAR.IAR_058_B
  let zombie := FabCards.IAR.IAR_059_R
  let action := FabCards.IAR.Meta.IAR_092_R_meta
  let state : GameState := {
    config := .ccDuel, cards := ⟨[bridge, zombie, action]⟩, active := some active, turn := 5,
    phase := .startPhase, turnOrder := [payer, opponent], pending := [.startPhaseWork active] }
  let state := (state.setLife payer 30).setLife opponent 30
  let (state, aura) ← placeCard state payer .permanent bridge
  let (state, hidden) ← placeCard state payer .banished zombie
  let state := updateSingleObject state hidden fun object => { object with faceDown := true }
  let (state, other) ← placeCard state payer .banished action
  let (state, eligible) ← if hasPayment then placeCard state payer .banished zombie else some (state, hidden)
  let (pending, _) ← (advance 64 state []).toOption
  let [trigger] := pending.pendingTriggers | none
  let resolved ← runActions pending [⟨.player active, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩]
  let saved ← if hasPayment then
    match resolved.pending with
    | .chooseModal _ _ _ _ [_, .prim (.recoverSelectedBanished owner id _)] _ :: _ =>
      if owner != payer || id != eligible then none else
        runActions resolved [⟨.player payer, .pickMode (if keep then 1 else 0)⟩]
    | _ => none
    else some resolved
  let paid := hasPayment && keep
  return bridge.wfBool && saved.locate hidden == some (.player payer .banished) &&
    saved.locate other == some (.player payer .banished) &&
    (saved.locate aura).isSome == paid &&
    (saved.zone (.player payer .graveyard)).any
      (fun id => (saved.objectFace? id).any (·.subtypes.contains .zombie)) == paid

#guard upkeep payer true true == some true
#guard upkeep opponent true true == some true
#guard upkeep opponent true false == some true
#guard upkeep opponent false false == some true

end FabTest.IarBridgeOfDamnation
