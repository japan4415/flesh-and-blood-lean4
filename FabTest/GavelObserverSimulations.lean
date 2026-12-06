module

import FabCards.PRM.JDG
import FabTest.CruSimulationFixtures
meta import FabCards.PRM.JDG
meta import FabTest.CruSimulationFixtures

/-!
# Tests: opponent first off-turn action observers (Gavel of Natural Order)
-/

namespace FabTest.GavelObserverSimulations

open Fab FabTest.CruSimulationFixtures

private def gavel := FabCards.PRM.JDG.JDG_005

private def instantCard : CardDef :=
  { id := ⟨"gavel-observer-instant"⟩
    front := { name := "Observer instant", types := [.instant], cost := some {} } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[gavel, instantCard]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority opponent 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 5, actionPoints := 1 }
    |>.setPool opponent { resources := 5, actionPoints := 1 }

/-- Pass priority to the indicated player until no priority frame remains. -/
private def passPriority (s : GameState) : Nat → Option GameState
  | 0 => some s
  | fuel + 1 =>
    match s.pending with
    | .priority p _ :: _ =>
      match runActions s [⟨.player p, .pass⟩] with
      | some next => passPriority next fuel
      | none => some s
    | _ => some s

private def countersOn (s : GameState) (id : ObjId) : Nat :=
  ((s.obj? id).map (fun o : Object => o.counterCount .plusOnePower)).getD 0

/-- The opponent's first off-turn card play adds one power counter to Gavel. -/
private def observerPlay : Option Bool := do
  let (s, gavelId) ← placeCard board payer .weapon gavel
  let (s, inst) ← placeInHand s opponent instantCard
  let played ← runActions s [⟨.player opponent, .playCard inst⟩]
  let trig ← played.pendingTriggers.head?
  let started ← runActions played [⟨.player payer, .pickTriggerStart payer⟩]
  let picked ← runActions started [⟨.player trig.controller, .pickTrigger trig.id⟩]
  let resolved ← passPriority picked 8
  return countersOn resolved gavelId == 1

/-- The controller's own card play during their turn does not add a counter. -/
private def ownTurnPlay : Option Bool := do
  let (s, gavelId) ← placeCard board payer .weapon gavel
  let (s, inst) ← placeInHand s payer instantCard
  let s := { s with pending := [.priority payer 0] }
  let played ← runActions s [⟨.player payer, .playCard inst⟩]
  return played.pendingTriggers.isEmpty && countersOn played gavelId == 0

#guard observerPlay == some true
#guard ownTurnPlay == some true

end FabTest.GavelObserverSimulations
