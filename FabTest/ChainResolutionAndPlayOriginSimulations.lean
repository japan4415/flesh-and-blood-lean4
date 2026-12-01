module

import FabCards.MPA
import FabCards.MST
import FabCards.OUT
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabCards.MST
meta import FabCards.OUT
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.ChainResolutionAndPlayOriginSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def blocker : CardDef :=
  { id := ⟨"resolution-fixture-blocker"⟩
    front := { name := "Fixture blocker", types := [.action], subtypes := [.attack],
               defense := some 5, power := some 3, cost := some { actionPoints := 1 } } }

private def board (card : CardDef) : GameState :=
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[card, blocker, OUT.OUT_234, OUT.OUT_235, OUT.OUT_236]⟩,
    active := some payer, turn := 3, turnOrder := [payer, opponent],
    phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 2, resources := 10 }

private def beginsAttack (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))

private def afterDefense (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def resolveAtLinkEnd (s : GameState) : Option GameState :=
  runActions s passBoth

private def resolveTrigger (s : GameState) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def legalOutsideHand (card : CardDef) : Bool :=
  ((do
    let (ready, hand) ← placeInHand (board card) payer card
    let (ready, arsenal) ← placeCard ready payer .arsenal card
    pure (!canPlayCard ready payer hand && canPlayCard ready payer arsenal)) : Option Bool).getD false

#guard [OUT.OUT_162_R, OUT.OUT_163_Y, OUT.OUT_164_B, OUT.OUT_168_R, OUT.OUT_169_Y, OUT.OUT_170_B].all legalOutsideHand

private def death (card token : CardDef) (mode : Nat) : Option Bool := do
  let (ready, id) ← placeCard (board card) payer .arsenal card
  let attack ← beginsAttack ready id
  let hit ← afterDefense attack
  let choice ← resolveTrigger hit
  let done ← runActions choice [⟨.player payer, .pickMode mode⟩]
  return hit.lifeOf opponent < 25 && controlledPermanentCount done opponent token.id == 1 &&
    controlledPermanentCount done payer token.id == 0

#guard death OUT.OUT_162_R OUT.OUT_235 0 == some true
#guard death OUT.OUT_163_Y OUT.OUT_236 1 == some true
#guard death OUT.OUT_164_B OUT.OUT_234 2 == some true

private def virulence (card : CardDef) (defend remove : Bool) : Option Bool := do
  let (ready, id) ← placeCard (board card) payer .arsenal card
  let (ready, defense) ← placeInHand ready opponent blocker
  let attack ← beginsAttack ready id
  let attacked ← if defend then runActions attack [⟨.player opponent, .defendCard defense⟩] else some attack
  let damaged ← afterDefense attacked
  let pending ← resolveAtLinkEnd damaged
  let actual ← if remove then do
    let link ← pending.combat.bind CombatChain.activeLink?
    let [defender] := link.defending | none
    pure ((destroyObject pending defender).1)
    else some pending
  let done ← resolveTrigger actual
  let reached ← done.combat
  return damaged.pendingTriggers.isEmpty && reached.step == .resolution && done.pendingTriggers.isEmpty &&
    controlledPermanentCount done opponent OUT.OUT_234.id == (if defend && !remove then 1 else 0)

#guard virulence OUT.OUT_168_R true false == some true
#guard virulence OUT.OUT_169_Y false false == some true
#guard virulence OUT.OUT_170_B true true == some true

private def drawAtResolution (card : CardDef) (transcended defend expect : Bool) : Option Bool := do
  let prepared := { (board card) with transcendedThisTurn := if transcended then [payer] else [] }
  let (ready, id) ← placeInHand prepared payer card
  let (ready, defense) ← placeInHand ready opponent blocker
  let (ready, saved) ← placeCard ready payer .deck blocker
  let attack ← beginsAttack ready id
  let attacked ← if defend then runActions attack [⟨.player opponent, .defendCard defense⟩] else some attack
  let damaged ← afterDefense attacked
  let queued ← resolveAtLinkEnd damaged
  let done ← if queued.pendingTriggers.isEmpty then some queued else resolveTrigger queued
  return (damaged.zone (.player payer .deck)).contains saved &&
    (done.zone (.player payer .hand)).length == (if expect then 1 else 0)

#guard drawAtResolution MST.MST_081_B true false true == some true
#guard drawAtResolution MST.MST_081_B false true false == some true
#guard drawAtResolution PEN.PEN_036_B false true true == some true
#guard drawAtResolution PEN.PEN_036_B false false false == some true

private def leavesLink (card : CardDef) (grantKeyword : Bool) : Option Bool := do
  let (ready, id) ← placeInHand (board card) payer card
  let (ready, nextAttack) ← placeInHand ready payer blocker
  let current ← beginsAttack ready id
  let link ← current.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let destination := Zone.player payer .deck
  let (removed, carried) ← moveObj current source destination .bottom
  let (replaced, incoming) ← moveObj removed nextAttack .combatChain
  let withAttack := { replaced with combat := replaced.combat.map (fun chain =>
    chain.updateActiveLink (fun active => { active with attack := some incoming })) }
  let event := Event.moved source carried .combatChain destination
  let triggered := queueArenaDepartures current withAttack [event]
  let (waiting, _) ← (advance 64 { triggered with pending := [.flushTriggers, .priority payer 0] } []).toOption
  let done ← resolveTrigger waiting
  let newAttack ← done.combat.bind CombatChain.activeLink?
  let power := (blocker.front.power.getD 0).toNat
  return newAttack.attack == some incoming &&
    linkHasKeyword done newAttack .goAgain == grantKeyword &&
    linkAttackPower done newAttack == power + (if grantKeyword then 0 else 1)

#guard leavesLink MPA.MPA_019_Y true == some true
#guard leavesLink MPA.MPA_021_B false == some true

end FabTest.ChainResolutionAndPlayOriginSimulations
