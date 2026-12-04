module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.RestlessCoalescence

open Fab FabCards FabTest.CruSimulationFixtures

private def donor (name : String) (aura : Bool) : CardDef :=
  { id := ⟨name⟩, front :=
    { name, types := [.action], subtypes := if aura then [.aura] else [.item] } }

private def fixtureAura : CardDef := donor "Restless Aura Fixture" true
private def item : CardDef := donor "Restless Item Fixture" false

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[MST.MST_133_Y, MON.MON_104, fixtureAura, item]⟩
    turn := 5, phase := .actionPhase, active := some payer, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  (s.setLife payer 30).setLife opponent 30

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def pick (id : Option ObjId) : Action := act (.pickShuffleCard id)

private def counters (s : GameState) (id : ObjId) : Nat :=
  ((s.obj? id).map (·.plusPowerCounters)).getD 0

private def transfer (amount : Nat) : Option Bool := do
  let (s, first) ← placeCard board payer .permanent fixtureAura
  let (s, second) ← placeCard s payer .permanent fixtureAura
  let (s, opposing) ← placeCard s opponent .permanent fixtureAura
  let (s, unrelated) ← placeCard s payer .permanent item
  let (s, card) ← placeInHand s payer MST.MST_133_Y
  let s := [(first, 2), (second, 1), (opposing, 3), (unrelated, 1)].foldl
    (fun state (id, count) => updateSingleObject state id (·.addCounterVal .plusOnePower count)) s
  let entered ← runActions s (act (.playCard card) :: passBoth)
  let growth ← (entered.zone (.player payer .permanent)).find? fun id =>
    (entered.cardDefOf? id).any (·.id == MST.MST_133_Y.id)
  let selecting ← resolveSingleTrigger entered
  let choices := legalFrameActions selecting
  let selected ← runActions selecting (([first, first, second].take amount).map (pick ∘ some))
  let (gathered, events) ← (step 64 selected (pick none)).toOption
  let use := act (.activateAbility growth 1)
  let activated ← if amount > 0 then runActions gathered (use :: passBoth) else some gathered
  return MST.MST_133_Y.wfBool && choices.contains (pick (some first)) &&
    choices.contains (pick (some second)) && choices.contains (pick none) &&
    !(choices.contains (pick (some opposing))) && !(choices.contains (pick (some unrelated))) &&
    (amount < 2 || !(legalFrameActions selected).contains (pick (some first))) &&
    counters selected first == 2 && counters gathered growth == amount &&
    counters gathered first == 2 - amount && counters gathered second == 1 - (amount - 2) &&
    counters gathered opposing == 3 && counters gathered unrelated == 1 &&
    (events.contains (.countersEmptied first .plusOnePower) == (amount ≥ 2)) &&
    counters activated growth == amount - 1 &&
    (activated.zone (.player payer .permanent)).length == (if amount > 0 then 5 else 4) &&
    !(legalActions activated).contains use

#guard [0, 1, 2, 3].all (fun amount => transfer amount == some true)

end FabTest.RestlessCoalescence
