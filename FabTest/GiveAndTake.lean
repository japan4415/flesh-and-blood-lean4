module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.GiveAndTake

open Fab FabCards FabTest.CruSimulationFixtures

private def action (cost : Nat) : CardDef := {
  id := ⟨"Give and Take fixture action " ++ toString cost⟩
  front := {
    name := "Fixture Action " ++ toString cost, types := [.action], defense := some 2
    cost := some { actionPoints := 1, resources := cost } } }

private def block : CardDef := {
  id := ⟨"Give and Take fixture block"⟩
  front := { name := "Fixture Block", types := [.block], defense := some 2, cost := some {} } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[OUT.OUT_185_R, action 1, action 3, action 4, block]⟩
    active := some payer, turn := 3, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩
private def choose (id : Option ObjId) : Action := act (.pickShuffleCard id)

private def scenario (boosted leaves : Bool) : Option Bool := do
  let (s, cheap) ← placeCard board payer .graveyard (action 1)
  let (s, medium) ← placeCard s payer .graveyard (action 3)
  let (s, expensive) ← placeCard s payer .graveyard (action 4)
  let (s, otherType) ← placeCard s payer .graveyard block
  let (s, defenderA) ← placeInHand s opponent (action 1)
  let (s, defenderB) ← placeInHand s opponent (action 1)
  let (s, defenderC) ← placeInHand s opponent block
  let (s, incoming) ← placeInHand s payer OUT.OUT_185_R
  let attacking ← runActions s (act (.playCard incoming) :: passBoth ++ passBoth)
  let defense ← runActions attacking [defend (.defendCard defenderA), defend (.defendCard defenderB),
    defend (.defendCard defenderC), defend .defendDone]
  let [first, second] := defense.pendingTriggers | none
  let queued ← runActions defense [act (.pickTriggerStart payer), act (.pickTrigger first.id),
    act (.pickTrigger second.id)]
  let link ← queued.combat.bind CombatChain.activeLink?
  let attack ← link.attack
  let ready := if boosted then updateSingleObject queued attack (·.addCounterVal .plusOnePower 1) else queued
  let ready ← if !leaves then some ready else do
    let (moved, events) := destroyObjToGraveyard ready attack
    some (rememberDepartedAttackPower ready moved events)
  let choosing ← runActions ready passBoth
  let opts := legalActions choosing
  let recovered := if boosted then medium else cheap
  let selecting ← runActions choosing [choose (some recovered)]
  let (result, events) ← (step 64 selecting (choose none)).toOption
  let firstInDeck ← (result.zone (.player payer .deck)).head?
  let recovery := if boosted then action 3 else action 1
  return OUT.OUT_185_R.wfBool && opts.contains (choose (some cheap)) &&
    (opts.contains (choose (some medium))) == boosted &&
    !(opts.contains (choose (some expensive))) && !(opts.contains (choose (some otherType))) &&
    events.contains (.revealed payer recovered recovery.id) &&
    (result.cardDefOf? firstInDeck).any (·.id == recovery.id)

#guard [false, true].all fun boosted => [false, true].all fun leaves => scenario boosted leaves == some true

end FabTest.GiveAndTake
