module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoRandomPerformanceSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVO

private def sample (name : String) (power : Int) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], subtypes := [.attack], power := some power } }

private def heavy := sample "Performance test six power" 6
private def light := sample "Performance test five power" 5
private def item := EVO_072_Y

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[EVO_237_Y, heavy, light, item]⟩, active := some payer,
    phase := .actionPhase, turn := 5, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 10 }

private def prepare (items : Nat) : Option (GameState × List ObjId) := do
  let (s, played) ← placeInHand board payer EVO_237_Y
  let (s, _) ← placeInHand s payer light
  let (s, _) ← placeCard s payer .deck heavy
  let (s, objects) ← ([payer, opponent].take items).foldlM (fun (state, ids) player => do
    let (next, id) ← placeCard state player .permanent item
    return (next, ids ++ [id])) (s, [])
  let attacked ← runActions s (⟨.player payer, .playCard played⟩ :: passBoth)
  let choosing ← resolveSingleTrigger attacked
  return (choosing, objects)

private def performance (high : Bool) (items : Nat) (selection : Nat) : Option Bool := do
  let (choosing, objects) ← prepare items
  let .chanceShuffle (.player player .hand) :: _ := choosing.pending | none
  let [first, second] := choosing.zone (.player payer .hand) | none
  let order := if (choosing.cardDefOf? first).any (·.id == heavy.id) == high then [first, second] else [second, first]
  let (discarded, events) ← (step 64 choosing ⟨.chance, .shuffleOrder order⟩).toOption
  let inGraveyard ← (discarded.zone (.player payer .graveyard)).find? fun id =>
    (discarded.cardDefOf? id).any (·.id == if high then heavy.id else light.id)
  let byChance := high && items > 1
  let options := match discarded.pending with
    | .chanceEffect _ _ _ _ outcomes :: _ => outcomes.length
    | _ => 0
  let reached ← if byChance then runActions discarded [⟨.chance, .pickMode selection⟩] else some discarded
  let destroyed := if !high then none else if byChance then objects[selection]? else objects.head?
  return player == payer && events.contains (.discardedAtRandom payer inGraveyard) &&
    (discarded.cardDefOf? inGraveyard).any (·.id == if high then heavy.id else light.id) &&
    options == (if byChance then items else 0) &&
    objects.all (fun id => (reached.locate id).isNone == (some id == destroyed))

#guard [0, 1, 2].all fun items => performance false items 0 == some true
#guard [0, 1, 2].all fun items => performance true items 0 == some true
#guard performance true 2 1 == some true

private def rejectsOutsideOutcome : Option Bool := do
  let (choosing, _) ← prepare 2
  let heavyFirst := (choosing.zone (.player payer .hand)).mergeSort fun a _ =>
    (choosing.cardDefOf? a).any (·.id == heavy.id)
  let sampled ← runActions choosing [⟨.chance, .shuffleOrder heavyFirst⟩]
  return ((step 64 sampled ⟨.chance, .pickMode 2⟩).toOption).isNone &&
    ((step 64 sampled ⟨.player payer, .pickMode 0⟩).toOption).isNone

#guard rejectsOutsideOutcome == some true

end FabTest.EvoRandomPerformanceSimulations
