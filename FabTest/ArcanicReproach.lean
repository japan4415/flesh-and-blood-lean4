module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.ArcanicReproach

open Fab FabCards FabTest.CruSimulationFixtures

private def reproach := OMN.OMN_052_B
private def lightning : CardDef := {
  id := ⟨"Reproach Lightning"⟩, front := {
    name := "Fixture Lightning", supertypes := [.talent .lightning], types := [.instant] } }
private def strike : CardDef := {
  id := ⟨"Reproach Attack"⟩, front := {
    name := "Fixture Attack", types := [.action],
    subtypes := [.attack], power := some 2, cost := some { actionPoints := 1 } } }
private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[reproach, lightning, strike]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  (s.setLife payer 30).setLife opponent 30

private def damage (s : GameState) (controller : PlayerId) : Option GameState :=
  ((advance 64 { s with pending := [
    .run controller ⟨999⟩ false [] [.prim (.dealDamage .generic (.seated payer) (.const 2))],
    .flushTriggers, .priority payer 0] } []).toOption).map Prod.fst

private def reveal (s : GameState) (card : ObjId) (accept : Bool) : Option GameState := do
  let choice ← resolveSingleTrigger s
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  runActions choice (if accept then [pick (some card), pick none] else [pick none])

private def oncePerTurn (accept : Bool) : Option Bool := do
  let (s, _) ← placeCard board payer .permanent reproach
  let (s, card) ← placeInHand s payer lightning
  let selfDamage ← damage s payer
  let first ← damage selfDamage opponent
  let settled ← reveal first card accept
  let later ← damage settled opponent
  let prior ← damage board opponent
  let (after, _) ← placeCard prior payer .permanent reproach
  let lateEntry ← damage after opponent
  return reproach.wfBool && selfDamage.pendingTriggers.isEmpty && first.pendingTriggers.length == 1 &&
    later.lifeOf payer == 24 && later.lifeOf opponent == (if accept then 29 else 30) &&
    later.locate card == some (.player payer .hand) &&
    later.pendingTriggers.isEmpty && lateEntry.pendingTriggers.isEmpty

private def combatDamage : Option Bool := do
  let (s, _) ← placeCard board payer .permanent reproach
  let (s, card) ← placeInHand s payer lightning
  let (s, attack) ← placeInHand s opponent strike
  let ready := { s.setPool opponent { actionPoints := 1 } with
    active := some opponent, pending := [.priority opponent 0] }
  let passes := passBoth.reverse
  let attacking ← runActions ready (⟨.player opponent, .playCard attack⟩ :: passes ++ passes)
  let hit ← runActions attacking ([⟨.player payer, .defendDone⟩] ++ passes ++ passes)
  let finished ← reveal hit card true
  return hit.pendingTriggers.length == 1 && finished.lifeOf payer == 28 && finished.lifeOf opponent == 29

private def startOfActionPhase : Option Bool := do
  let (s, aura) ← placeCard board payer .permanent reproach
  let (starting, _) ← (advance 64 { s with phase := .startPhase, pending := [.actionPhaseStart payer] } []).toOption
  let finished ← resolveSingleTrigger starting
  return finished.locate aura == none && (finished.zone (.player payer .graveyard)).length == 1

#guard oncePerTurn false == some true
#guard oncePerTurn true == some true
#guard combatDamage == some true
#guard startOfActionPhase == some true

end FabTest.ArcanicReproach
