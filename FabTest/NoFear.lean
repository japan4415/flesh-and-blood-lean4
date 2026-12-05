module

import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.NoFear

open Fab FabCards FabTest.CruSimulationFixtures

private def noFear := HVY.HVY_016_R

private def attack (power : Int) : CardDef := {
  id := ⟨"No Fear fixture " ++ toString power⟩
  front := { name := "Attack Fixture", types := [.action], subtypes := [.attack], power := some power } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[noFear, attack 5, attack 6, attack 7]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  (s.setLife payer 30).setLife opponent 30

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def expectedPrevention (s : GameState) (amount : Nat) : Bool :=
  s.activeReplacements.any fun effect =>
    effect.controller == payer && effect.action == .fixedPrevent amount none

private def scenario (count : Nat) : Option Bool := do
  let (s, low) ← placeInHand board payer (attack 5)
  let (s, one) ← placeInHand s payer (attack 6)
  let (s, two) ← placeInHand s payer (attack 7)
  let (s, play) ← placeInHand s payer noFear
  let selecting ← runActions s [act (.playCard play)]
  let options := legalActions selecting
  let first := [one, two].take count
  let moves := first.map (fun id => act (.pickShuffleCard (some id)))
  let paid ← runActions selecting (moves ++ [act (.pickShuffleCard none)])
  let banished := paid.zone (.player payer .banished)
  let resolved ← runActions paid passBoth
  let expected := 2 + count
  let (firstHit, firstEvents) := applyDamageWithPrevention resolved payer .arcane 1 (some (opponent, low))
  let (secondHit, _) := applyDamageWithPrevention firstHit payer .arcane 3 (some (opponent, low))
  let (ending, _) ← (advance 64 { secondHit with pending := [.endPhaseStart payer] } []).toOption
  let finished ← if count == 0 then some ending else do
    let [trigger] := ending.pendingTriggers | none
    runActions ending [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  return noFear.wfBool && options.contains (act (.pickShuffleCard none)) &&
    !(options.contains (act (.pickShuffleCard (some low)))) &&
    [one, two].all (fun id => options.contains (act (.pickShuffleCard (some id)))) &&
    banished.length == count && expectedPrevention resolved expected &&
    firstHit.lifeOf payer == 30 && !firstEvents.contains (.damageDealt payer .arcane 1) &&
    secondHit.lifeOf payer == 27 && !expectedPrevention secondHit expected &&
    (finished.zone (.player payer .banished)).isEmpty &&
    (finished.zone (.player payer .hand)).length == 3

#guard scenario 0 == some true
#guard scenario 1 == some true
#guard scenario 2 == some true

end FabTest.NoFear
