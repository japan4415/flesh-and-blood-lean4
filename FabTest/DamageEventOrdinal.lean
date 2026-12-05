module

import FabCards.HNT
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.DamageEventOrdinal

open Fab FabCards FabTest.CruSimulationFixtures

private def strike : CardDef :=
  { id := ⟨"Fixture small attack"⟩
    front := {
      name := "Fixture small attack", types := [.action], subtypes := [.attack], power := some 4,
      cost := some { actionPoints := 1 } } }

private def bolt : CardDef :=
  { id := ⟨"Fixture arcane bolt"⟩
    front := {
      name := "Fixture arcane bolt", types := [.instant], cost := some {},
      playEffect := some { body := .prim (.dealDamage .arcane .opposingHero (.const 2)) } } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, strike, bolt]⟩,
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 40).setPool payer { resources := 8, actionPoints := 4 }

private def damage (s : GameState) (preventable : Bool := true) : GameState :=
  (applyDamageWithPrevention s payer .arcane 2 (preventable := preventable)).1

private def capped (card : CardDef) (discard : Bool) : Option Bool := do
  let (s, id) ← placeInHand (board card) payer card
  let action := if discard then act (.activateAbility id 0) else act (.playCard id)
  let shielded ← runActions s (action :: passBoth)
  let first := damage shielded
  let unpreventable := damage first false
  let second := damage unpreventable
  let third := damage second
  let fourth := damage third
  return card.front.wfBool && shielded.activeReplacements.length == 1 &&
    [first, unpreventable, second, third, fourth].map (·.lifeOf payer) == [19, 17, 16, 15, 13] &&
    third.activeReplacements.isEmpty

#guard capped HNT.HNT_222_R true == some true
#guard capped HNT.HNT_230_R false == some true

private def shoot (s : GameState) : Option GameState := do
  let (s, id) ← placeInHand s payer bolt
  runActions s (act (.playCard id) :: passBoth)

private def roses : Option Bool := do
  let card := HNT.HNT_256_Y
  let (s, _) ← placeCard (board card) payer .permanent card
  let first ← shoot s
  let rewarded ← resolveSingleTrigger first
  let second ← shoot rewarded
  return card.front.wfBool && first.lifeOf payer == 20 && second.lifeOf payer == 21 &&
    second.lifeOf opponent == 36 && second.pendingTriggers.isEmpty

#guard roses == some true

private def valley (arcane : Bool) : Option Bool := do
  let card := ROS.ROS_077_Y
  let (s, _) ← placeCard (board card) payer .permanent card
  let (s, _) ← placeCard s payer .deck strike
  let (s, _) ← placeCard s payer .deck strike
  let first ← if arcane then shoot s else do
    let (s, id) ← placeInHand s payer strike
    let defending ← runActions s (act (.playCard id) :: passBoth ++ passBoth)
    runActions defending ([other .defendDone] ++ passBoth ++ passBoth)
  let rewarded ← resolveSingleTrigger first
  let second ← shoot rewarded
  return card.front.wfBool && (rewarded.zone (.player payer .hand)).length == 1 &&
    (second.zone (.player payer .hand)).length == 1 && second.pendingTriggers.isEmpty

#guard [false, true].all fun arcane => valley arcane == some true

end FabTest.DamageEventOrdinal
