module

import FabCards.PEN
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.SigilDepartureSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def deckCard (attack : Bool) : CardDef :=
  { id := ⟨"sigil-departure-fixture-" ++ toString attack⟩
    front := {
      name := "Fixture deck card", types := [.action]
      subtypes := if attack then [.attack] else []
      cost := some { actionPoints := 1 }, power := if attack then some 3 else none } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [deckCard true, deckCard false]⟩
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 31).setLife opponent 35).setPool payer { actionPoints := 2, resources := 4 }

private def resolveOne (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def depart (sigil : CardDef) (topIsAttack : Bool) : Option (GameState × List Event) := do
  let (s, _) ← placeCard (board [sigil]) payer .permanent sigil
  let (s, _) ← placeCard s payer .deck (deckCard topIsAttack)
  let (waiting, _) ← (advance 64 { s with pending := [.actionPhaseStart payer] } []).toOption
  let destroyed ← resolveOne waiting
  let [reward] := destroyed.pendingTriggers | none
  let chosen ← runActions destroyed [
    ⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger reward.id⟩,
    ⟨.player payer, .pass⟩ ]
  (step 64 chosen ⟨.player opponent, .pass⟩).toOption

private def arknight (isAttack : Bool) : Option Bool := do
  let (after, events) ← depart ROS.ROS_133_B isAttack
  let revealed := events.any fun
    | .revealed owner _ card => owner == payer && card == (deckCard isAttack).id
    | _ => false
  return revealed && (after.zone (.player payer .hand)).length == (if isAttack then 1 else 0) &&
    (after.zone (.player payer .deck)).length == (if isAttack then 0 else 1)

#guard arknight true == some true
#guard arknight false == some true

private def temporal (isAttack : Bool) : Option Bool := do
  let (after, events) ← depart ROS.ROS_182_B isAttack
  let [card] := after.zone (.player payer .banished) | none
  let banned := events.any fun
    | .banished owner id false _ => owner == payer && id == card
    | _ => false
  return banned && canPlayFromBanished after payer card true == !isAttack &&
    !(canPlayFromBanished (after.expireEffects .thisTurn) payer card true)

#guard temporal true == some true
#guard temporal false == some true
#guard (depart ROS.ROS_230_B false).any (fun (after, _) => after.lifeOf payer == 32)

end FabTest.SigilDepartureSimulations
