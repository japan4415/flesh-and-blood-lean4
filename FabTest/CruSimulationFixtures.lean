module

public import Fab.Engine.Step
public meta import Fab.Engine.Step

/-! # Shared fixtures for the Crucible of War rule simulations -/

@[expose] public section

namespace FabTest.CruSimulationFixtures

open Fab

/-- The acting player in a synthetic two-player scenario. -/
def payer : PlayerId := ⟨0⟩

/-- The other player in a synthetic two-player scenario. -/
def opponent : PlayerId := ⟨1⟩

/-- The turn player and opponent each pass priority once. -/
def passBoth : List Action := [⟨.player payer, .pass⟩, ⟨.player opponent, .pass⟩]

/-- Place a synthetic card into a player's zone, using a fresh physical identifier. -/
def placeCard (state : GameState) (player : PlayerId) (zone : ZoneKind) (card : CardDef) :
    Option (GameState × ObjId) :=
  addObject state (.player player zone)
    { kind := .card ⟨state.nextId⟩ card.id, owner := player, controller := player
      timestamp := ⟨0⟩ } .top

/-- Place a synthetic card in its owner's hand. -/
def placeInHand (state : GameState) (player : PlayerId) (card : CardDef) :
    Option (GameState × ObjId) :=
  placeCard state player .hand card

/-- Run a finite list of actions against the existing interpreter. -/
def runActions (state : GameState) (actions : List Action) : Option GameState :=
  actions.foldlM (fun current action => ((step 64 current action).toOption).map Prod.fst) state

/-- Put the only queued trigger on the stack and pass priority in turn order. -/
def resolveSingleTrigger (state : GameState) : Option GameState := do
  let turnPlayer ← state.active
  let [trigger] := state.pendingTriggers | none
  let passes := if turnPlayer == payer then passBoth else passBoth.reverse
  runActions state ([⟨.player turnPlayer, .pickTriggerStart trigger.controller⟩,
    ⟨.player trigger.controller, .pickTrigger trigger.id⟩] ++ passes)

end FabTest.CruSimulationFixtures

end
