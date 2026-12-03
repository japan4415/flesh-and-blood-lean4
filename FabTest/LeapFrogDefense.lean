module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.LeapFrogDefense

open Fab FabCards FabTest.CruSimulationFixtures

private def attack (name : String) (forbidsEquipment : Bool := false) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := [.attack], power := some 5
      cost := some { actionPoints := 1 }
      abilities := if forbidsEquipment then [.static_ none .self_ .forbidEquipmentDefenseOnAttack] else [] } }

private def attackReaction : CardDef :=
  { id := ⟨"Leap Frog attack reaction"⟩
    front := { name := "Leap Frog attack reaction", types := [.attackReaction], cost := some {} } }

private def defenseReaction : CardDef :=
  { id := ⟨"Leap Frog defense reaction"⟩
    front := { name := "Leap Frog defense reaction", types := [.defenseReaction], cost := some {}, defense := some 1 } }

private def activation : CardDef :=
  { id := ⟨"Leap Frog activation source"⟩
    front := {
      name := "Leap Frog activation source", types := [.equipment], subtypes := [.head]
      abilities := [.activated .attackReaction false {} [] none false { body := .nop }] } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 3, actionPoints := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def openAttack (s : GameState) (source : ObjId) : Option GameState :=
  runActions s (act (.playCard source) :: passBoth ++ passBoth)

private def reactionWindow (s : GameState) : Option GameState :=
  runActions s (defend .defendDone :: passBoth)

private def oneDefense (card : CardDef) (slot : ZoneKind) (activated accept : Bool) : Option Bool := do
  let incoming := attack "Leap Frog incoming attack"
  let (s, gear) ← placeCard (board [card, incoming, attackReaction, activation]) opponent slot card
  let (s, id) ← placeInHand s payer incoming
  let (s, reaction) ← placeInHand s payer attackReaction
  let (s, activeEquipment) ← placeCard s payer .head activation
  let opened ← openAttack s id
  let reacting ← reactionWindow opened
  let use := if activated then .activateAbility activeEquipment 0 else .playCard reaction
  let waiting ← runActions reacting [act use]
  let [trigger] := waiting.pendingTriggers | none
  let offered ← resolveSingleTrigger waiting
  let done ← runActions offered [defend (.pickMay accept)]
  let link ← done.combat.bind CombatChain.activeLink?
  return card.wfBool && trigger.source == gear && trigger.controller == opponent &&
    (legalActions offered).contains (defend (.pickMay accept)) &&
    link.defending == (if accept then [gear] else []) &&
    link.defendingEquipmentOrigins == (if accept then [(gear, .player opponent slot)] else []) &&
    done.locate gear == some (if accept then .combatChain else .player opponent slot) &&
    linkTotalDefense done link == (if accept then 1 else 0)

#guard [(HNT.HNT_169, ZoneKind.head), (HNT.HNT_170, .chest), (HNT.HNT_171, .arms), (HNT.HNT_172, .legs)].all
  fun (card, slot) => [false, true].all fun activated => [false, true].all fun accept =>
    oneDefense card slot activated accept == some true

private def rejectedDefense (alreadyDefending : Bool) : Option Bool := do
  let card := HNT.HNT_171
  let incoming := attack "Leap Frog restricted attack" (!alreadyDefending)
  let (s, gear) ← placeCard (board [card, incoming, attackReaction, defenseReaction]) opponent .arms card
  let (s, attackerGear) ← placeCard s payer .arms card
  let (s, id) ← placeInHand s payer incoming
  let (s, reaction) ← placeInHand s payer attackReaction
  let (s, _) ← placeInHand s opponent defenseReaction
  let opened ← openAttack s id
  let selected ← if alreadyDefending then runActions opened [defend (.defendCard gear)] else some opened
  let reacting ← reactionWindow selected
  let queued ← runActions reacting [act (.playCard reaction)]
  let [trigger] := queued.pendingTriggers | none
  let after ← resolveSingleTrigger queued
  let link ← after.combat.bind CombatChain.activeLink?
  return trigger.source == gear && trigger.source != attackerGear &&
    !(legalActions after).contains (defend (.pickMay true)) &&
    link.defending == (if alreadyDefending then [gear] else []) &&
    after.locate gear == some (if alreadyDefending then .combatChain else .player opponent .arms)

#guard [false, true].all fun prior => rejectedDefense prior == some true

private def movingBetweenLinks : Option Bool := do
  let card := HNT.HNT_172
  let first := attack "Leap Frog prior attack"
  let second := attack "Leap Frog active attack"
  let (s, gear) ← placeCard (board [card, first, second, attackReaction]) opponent .legs card
  let (s, oldAttack) ← placeInHand s payer first
  let (s, newAttack) ← placeInHand s payer second
  let (s, reaction) ← placeInHand s payer attackReaction
  let opened ← openAttack s oldAttack
  let selected ← runActions opened [defend (.defendCard gear)]
  let reacting ← reactionWindow selected
  let previous ← runActions reacting (passBoth ++ passBoth)
  let past ← previous.combat.bind CombatChain.activeLink?
  let next ← openAttack previous newAttack
  let ready ← reactionWindow next
  let queued ← runActions ready [act (.playCard reaction)]
  let asked ← resolveSingleTrigger queued
  let joined ← runActions asked [defend (.pickMay true)]
  let chain ← joined.combat
  let old ← chain.links.find? (·.linkId == past.linkId)
  let latest ← chain.activeLink?
  let (closed, events) := closeChainObj joined gear
  return past.defending == [gear] && old.defending.isEmpty && old.defendingEquipmentOrigins.isEmpty &&
    latest.defending == [gear] && latest.defendingEquipmentOrigins == [(gear, .player opponent .legs)] &&
    (joined.zone .combatChain).count gear == 1 && closed.locate gear == none &&
    events.contains (.destroyed gear) && (closed.zone (.player opponent .graveyard)).length == 1

#guard movingBetweenLinks == some true

end FabTest.LeapFrogDefense
