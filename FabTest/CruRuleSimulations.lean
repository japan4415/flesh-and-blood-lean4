module

import Fab.Engine.Step
meta import Fab.Engine.Step

/-!
# Crucible of War rule simulations

The scenarios use synthetic objects to check individual rule interactions against the
Lean interpreter. Collector numbers identify the source of each scenario.
-/

namespace FabTest.CruRuleSimulations

open Fab

private def payer : PlayerId := ⟨0⟩
private def opponent : PlayerId := ⟨1⟩

private def payment : CardDef :=
  { id := ⟨"simulation-payment"⟩
    front := { name := "One-resource action", types := [.action]
               cost := some { actionPoints := 1, resources := 1 } } }

private def token : CardDef :=
  { id := ⟨"simulation-token"⟩
    front := { name := "Test aura", types := [.token], subtypes := [.aura] } }

-- CRU000 motivates a triggered effect generated during payment (CR 1.14.3, 6.6, 8.6.3).
private def resource (abilities : List Ability) : CardDef :=
  { id := ⟨"simulation-resource"⟩
    front := { name := "Three-resource card", types := [.resource], color := some .blue
               pitch := some 3, abilities := abilities } }

private def placeInHand (state : GameState) (card : CardDef) : Option (GameState × ObjId) :=
  addObject state (.player payer .hand)
    { kind := .card ⟨state.nextId⟩ card.id, owner := payer, controller := payer
      timestamp := ⟨0⟩ } .top

private def runActions (state : GameState) (actions : List Action) : Option GameState :=
  actions.foldlM (fun current action => ((step 64 current action).toOption).map Prod.fst) state

private def payWith (pitchedCard : CardDef) : Option GameState := do
  let state : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[payment, pitchedCard, token]⟩
      turn := 2, turnOrder := [payer, opponent], active := some payer
      phase := .actionPhase, pending := [.priority payer 0] }
  let ready := ((state.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }
  let (withResource, pitchId) ← placeInHand ready pitchedCard
  let (withAction, actionId) ← placeInHand withResource payment
  runActions withAction
    [⟨.player payer, .playCard actionId⟩, ⟨.player payer, .pitchCard pitchId⟩]

private def pitchTriggerCreatesOneToken : Option Bool := do
  let triggered := resource
    [.triggered .onPitch false none none { body := .prim (.createToken .controller token.id 1) }]
  let paid ← payWith triggered
  let queued ← paid.pendingTriggers.head?
  let resolved ← runActions paid
    [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger queued.id⟩,
     ⟨.player payer, .pass⟩, ⟨.player opponent, .pass⟩]
  let arena := Zone.player payer .permanent
  let created ← (resolved.zone arena).head?
  return paid.pendingTriggers.length == 1 &&
    (paid.zone arena).isEmpty &&
    (resolved.zone arena).length == 1 &&
    (resolved.obj? created).any (fun obj =>
      obj.kind == .token token.id && obj.controller == payer) &&
    (resolved.zone (.player opponent .permanent)).isEmpty &&
    resolved.pendingTriggers.isEmpty &&
    (paid.poolOf payer).resources == 2 && (resolved.poolOf payer).resources == 2

#guard pitchTriggerCreatesOneToken == some true
#guard (payWith (resource [])).any fun paid =>
  paid.pendingTriggers.isEmpty && (paid.zone (.player payer .permanent)).isEmpty &&
    (paid.poolOf payer).resources == 2

end FabTest.CruRuleSimulations
