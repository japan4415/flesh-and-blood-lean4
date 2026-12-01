module

import FabCards.CRU
import FabCards.MON
import FabCards.PEN
import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.CRU
meta import FabCards.MON
meta import FabCards.PEN
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.LookedAtDeckBanishSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def action : CardDef :=
  { id := ⟨"deck-banish-action"⟩
    front := { name := "Fixture action", types := [.action], cost := some {} } }

private def attack : CardDef :=
  { id := ⟨"deck-banish-attack"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack]
      cost := some { actionPoints := 1 }, power := some 4, defense := some 3 } }

private def reaction : CardDef :=
  { id := ⟨"deck-banish-reaction"⟩
    front := { name := "Fixture reaction", types := [.attackReaction], cost := some {} } }

private def weapon : CardDef :=
  { id := ⟨"deck-banish-weapon"⟩
    front := { name := "Fixture weapon", types := [.weapon], subtypes := [.sword], power := some 2 } }

private def board (card : CardDef) : GameState :=
  let start : GameState := {
    config := .ccDuel, cards := ⟨[card, action, attack, reaction, weapon, MST.MST_023, MST.MST_024]⟩, active := some payer,
    phase := .actionPhase, turn := 6, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((start.setLife payer 20).setLife opponent 20).setPool payer { resources := 10, actionPoints := 3 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩
private def select (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩

private def creditedBanish (owner : PlayerId) (object : ObjId) (actor : PlayerId) : Event → Bool
  | .banished player id false (some credit) => player == owner && id == object && credit == actor
  | _ => false

private def tome (pickAction : Bool) : Option Bool := do
  let (s, hidden) ← placeCard (board UPR.UPR_168_B) payer .deck reaction
  let (s, second) ← placeCard s payer .deck attack
  let (s, top) ← placeCard s payer .deck action
  let (s, tomeId) ← placeInHand s payer UPR.UPR_168_B
  let viewing ← runActions s (play tomeId :: passBoth)
  let chosen := if pickAction then top else second
  let selected ← runActions viewing [select (some chosen)]
  let (resolved, events) ← (step 64 selected (select none)).toOption
  let [banished] ← some (resolved.zone (.player payer .banished)) | none
  return (legalActions viewing).contains (select (some top)) &&
    (legalActions viewing).contains (select (some second)) &&
    !(legalActions viewing).contains (select none) &&
    !(legalActions viewing).contains (select (some hidden)) &&
    canPlayFromBanished resolved payer banished true == pickAction &&
    events.any (creditedBanish payer banished payer) &&
    (resolved.zone (.player payer .deck)) == [if pickAction then second else top, hidden]

#guard tome false == some true
#guard tome true == some true

private def shadow (accept : Bool) : Option Bool := do
  let (s, viewed) ← placeCard (board MON.MON_193_R) payer .deck action
  let (s, source) ← placeInHand s payer MON.MON_193_R
  let (s, id) ← placeInHand s payer attack
  let buffed ← runActions s (play source :: passBoth)
  let entered ← runActions buffed (play id :: (passBoth ++ passBoth))
  let link ← entered.combat.bind CombatChain.activeLink?
  let hit ← runActions entered (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let [trigger] ← some hit.pendingTriggers | none
  let viewing ← runActions hit ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let resolved ← runActions viewing ((if accept then [select (some viewed)] else []) ++ [select none])
  let banished := resolved.zone (.player payer .banished)
  return linkAttackPower entered link == 5 && linkHasKeyword entered link .goAgain &&
    banished.length == (if accept then 1 else 0) &&
    (resolved.zone (.player payer .deck)).contains viewed == !accept &&
    banished.all (fun id => !canPlayFromBanished resolved payer id)

#guard shadow false == some true
#guard shadow true == some true

private def decree (handDefense eligible : Bool) : Option Bool := do
  let (s, deckId) ← placeCard (board CRU.CRU_083_Y) payer .deck (if eligible then reaction else action)
  let (s, weaponId) ← placeCard s payer .weapon weapon
  let (s, blocker) ← placeInHand s opponent attack
  let (s, decreeId) ← placeInHand s payer CRU.CRU_083_Y
  let defend ← runActions s (⟨.player payer, .attackWeapon weaponId⟩ :: (passBoth ++ passBoth))
  let defended ← if handDefense then runActions defend [⟨.player opponent, .defendCard blocker⟩]
    else some defend
  let response ← runActions defended (⟨.player opponent, .defendDone⟩ :: passBoth)
  let pending ← runActions response (play decreeId :: passBoth)
  let link ← pending.combat.bind CombatChain.activeLink?
  let resolved ← if handDefense then
    runActions pending ((if eligible then [select (some deckId)] else []) ++ [select none])
    else some pending
  let banished := resolved.zone (.player payer .banished)
  let allowed := handDefense && eligible
  let closed := (closeCombatChainStep resolved).1
  return linkAttackPower pending link == 5 &&
    banished.length == (if allowed then 1 else 0) &&
    banished.all (fun id => canPlayFromBanished resolved payer id &&
      !canPlayFromBanished resolved payer id true && !canPlayFromBanished closed payer id)

#guard [false, true].all fun defended => [false, true].all fun eligible =>
  decree defended eligible == some true

private def resolveOne (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def serpent (transcended : Bool) (mode : Nat) : Option Bool := do
  let card := PEN.PEN_262_B
  let ready := { (board card) with transcendedThisTurn := if transcended then [payer] else [] }
  let (s, ownDeck) ← placeCard ready payer .deck action
  let (s, third) ← placeCard s opponent .deck attack
  let (s, selected) ← placeCard s opponent .deck reaction
  let (s, first) ← placeCard s opponent .deck action
  let (s, id) ← placeInHand s payer card
  let queued ← runActions s (play id :: passBoth)
  let offered ← resolveOne queued
  let prepared ← if transcended then some offered else
    runActions offered [⟨.player payer, .pickMode mode⟩]
  let created := (prepared.zone (.player payer .hand)).filterMap (prepared.cardDefOf? ·) |>.map (·.id)
  let expected := if transcended then [MST.MST_023.id, MST.MST_024.id]
    else if mode == 0 then [MST.MST_023.id] else [MST.MST_024.id]
  let defending ← runActions prepared passBoth
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let viewing ← resolveOne hit
  let chosen ← runActions viewing [select (some selected)]
  let (completed, events) ← (step 64 chosen (select none)).toOption
  let [banished] ← some (completed.zone (.player opponent .banished)) | none
  return expected.all created.contains && created.length == expected.length &&
    (legalActions viewing).contains (select (some first)) &&
    !(legalActions viewing).contains (select (some third)) &&
    !(legalActions viewing).contains (select none) &&
    completed.zone (.player opponent .deck) == [first, third] &&
    completed.zone (.player payer .deck) == [ownDeck] &&
    events.any (creditedBanish opponent banished payer)

#guard serpent false 0 == some true
#guard serpent false 1 == some true
#guard serpent true 0 == some true

end FabTest.LookedAtDeckBanishSimulations
