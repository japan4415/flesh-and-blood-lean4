module

import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.DeathmatchArena

open Fab FabCards FabTest.CruSimulationFixtures

private def arena := HVY.HVY_000
private def gold := DYN.DYN_243
private def third : PlayerId := ⟨2⟩
private def fourth : PlayerId := ⟨3⟩

private def hero : CardDef := {
  id := ⟨"Deathmatch Hero"⟩, front := { name := "Fixture Hero", types := [.hero], life := some 20 } }
private def attack : CardDef := {
  id := ⟨"Deathmatch Attack"⟩, front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 3 } }
private def ally : CardDef := {
  id := ⟨"Deathmatch Ally"⟩, front := {
    name := "Fixture Ally", types := [.action], subtypes := [.ally], life := some 3 } }

private def state : GameState :=
  let base : GameState := {
    config := { format := .upf, mode := .upf 4 }, cards := ⟨[arena, gold, hero, attack, ally]⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent, fourth, third],
    pending := [.priority payer 0] }
  (((base.setLife payer 20).setLife opponent 2).setLife third 20).setLife fourth 20

private def targetGrant : Option Bool := do
  let (s, card) ← addObject state .stack {
    kind := .card ⟨0⟩ attack.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let (s, offsideAlly) ← placeCard s fourth .permanent ally
  let (withArena, _) ← placeCard s opponent .permanent arena
  return arena.wfBool && !validAttackRecipient s payer (.hero fourth) (some card) &&
    validAttackRecipient withArena payer (.hero fourth) (some card) &&
    !validAttackRecipient withArena payer (.ally offsideAlly) (some card)

private def lethal (controller : PlayerId) (lifeLoss : Bool) : Option Bool := do
  let (s, landmark) ← placeCard state opponent .permanent arena
  let s := updateSingleObject s landmark (fun obj => { obj with controller })
  let (s, source) ← placeCard s payer .hero hero
  let instruction := if lifeLoss then Effect.prim (.loseLife (.seated opponent) (.const 2))
    else Effect.prim (.dealDamage .arcane (.seated opponent) (.const 2))
  let (dealt, events) ← (advance 64 { s with
    pending := [.run payer source false [] [instruction], .gameStateProcess, .priority payer 0] } []).toOption
  if lifeLoss || controller == opponent then
    return dealt.pendingTriggers.isEmpty && (dealt.zone (.player payer .permanent)).isEmpty
  let [trigger] := dealt.pendingTriggers | none
  let choices := [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player controller, .pickTrigger trigger.id⟩]
  let passes := [payer, fourth, third].map fun player => Action.mk (.player player) .pass
  let done ← runActions dealt (choices ++ passes)
  let created := (done.zone (.player payer .permanent)).countP fun id =>
    (done.cardDefOf? id).any (fun card => card.id == gold.id)
  return dealt.lifeOf opponent == 0 && !dealt.turnOrder.contains opponent &&
    (dealt.locate landmark).isNone && trigger.controller == controller &&
    events.contains (.heroDealtLethalDamage payer opponent) && created == 4

#guard targetGrant == some true
#guard lethal third false == some true
#guard lethal opponent false == some true
#guard lethal third true == some true

end FabTest.DeathmatchArena
