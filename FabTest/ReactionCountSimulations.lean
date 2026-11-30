module

import FabCards.MPA
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.ReactionCountSimulations

open Fab FabTest.CruSimulationFixtures

private def agony := FabCards.MPA.MPA_018_Y
private def destruction := FabCards.MPA.MPA_022_R
private def silver := FabCards.EVR.EVR_195
private def pox := FabCards.OUT.OUT_234
private def filler := FabCards.WTR.WTR_203_R

private def attackReaction : CardDef :=
  { id := ⟨"reaction-count-test-attack"⟩
    front := { name := "Fixture attack reaction", types := [.attackReaction], cost := some {} } }

private def defenseReaction : CardDef :=
  { id := ⟨"reaction-count-test-defense"⟩
    front := { name := "Fixture defense reaction", types := [.defenseReaction], cost := some {}, defense := some 1 } }

private def equipment : CardDef :=
  { id := ⟨"reaction-count-test-equipment"⟩
    front :=
      { name := "Fixture reaction ability", types := [.equipment], subtypes := [.head],
        abilities := [.activated .attackReaction false {} [] none false { body := .nop }] } }

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, attackReaction, defenseReaction, equipment, silver, pox, filler]⟩, active := some payer,
      turn := 10, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { resources := 10, actionPoints := 4 }

private def play (p : PlayerId) (id : ObjId) : Action := ⟨.player p, .playCard id⟩

private def startReactionWindow (s : GameState) (attack : ObjId) : Option GameState := do
  let defending ← runActions s (play payer attack :: (passBoth ++ passBoth))
  runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)

private def countedReactions : Option Bool := do
  let (s, source) ← placeInHand (board agony) payer agony
  let (s, first) ← placeInHand s payer attackReaction
  let (s, second) ← placeInHand s payer attackReaction
  let (s, ability) ← placeCard s payer .head equipment
  let (s, arsenal) ← placeCard s opponent .arsenal defenseReaction
  let reacting ← startReactionWindow s source
  let two ← runActions reacting ([play payer first] ++ passBoth ++ [play payer second] ++ passBoth)
  let early ← two.combat.bind CombatChain.activeLink?
  let third ← runActions two (⟨.player payer, .activateAbility ability 0⟩ :: passBoth)
  let late ← third.combat.bind CombatChain.activeLink?
  let hit ← runActions third passBoth
  let [trigger] := hit.pendingTriggers | none
  let settled ← runActions hit ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  return early.attackReactionCount == 2 && late.attackReactionCount == 3 &&
    linkAttackPower third late == linkAttackPower two early + 3 &&
    (settled.locate arsenal).isNone && (settled.zone (.player opponent .banished)).length == 1

#guard countedReactions == some true

private def resolvePendingTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  let stacked ← runActions s [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  let .priority player _ :: _ := stacked.pending | none
  runActions stacked (if player == payer then passBoth else passBoth.reverse)

private def firstReactionByEachHero : Option Bool := do
  let (s, source) ← placeInHand (board destruction) payer destruction
  let (s, first) ← placeInHand s payer attackReaction
  let (s, second) ← placeInHand s payer attackReaction
  let (s, other) ← placeInHand s opponent defenseReaction
  let (s, ownLast) ← placeCard s payer .deck filler
  let (s, theirLast) ← placeCard s opponent .deck filler
  let (s, _) ← placeCard s payer .deck filler
  let (s, _) ← placeCard s opponent .deck filler
  let (s, _) ← placeCard s payer .deck filler
  let (s, _) ← placeCard s opponent .deck filler
  let reacting ← startReactionWindow s source
  let waiting ← runActions reacting [play payer first]
  let infected ← resolvePendingTrigger waiting
  let one ← resolvePendingTrigger infected
  let repeated ← runActions one (passBoth ++ [play payer second])
  let next ← runActions repeated (passBoth ++ [⟨.player payer, .pass⟩, play opponent other])
  let link ← next.combat.bind CombatChain.activeLink?
  let infectedAgain ← resolvePendingTrigger next
  let two ← resolvePendingTrigger infectedAgain
  let hit ← runActions two (passBoth ++ passBoth)
  let banished (state : GameState) (p : PlayerId) := (state.zone (.player p .banished)).length
  return controlledPermanentCount infected payer pox.id == 1 &&
    controlledPermanentCount infected opponent pox.id == 1 &&
    banished infected payer == 1 && banished infected opponent == 1 &&
    controlledPermanentCount one payer silver.id == 1 &&
    repeated.pendingTriggers.isEmpty && banished repeated payer == 1 && banished repeated opponent == 1 &&
    controlledPermanentCount two payer pox.id == 2 &&
    controlledPermanentCount two opponent pox.id == 2 &&
    controlledPermanentCount two payer silver.id == 2 &&
    banished two payer == 2 && banished two opponent == 2 &&
    link.reactionCardPlayers.contains payer && link.reactionCardPlayers.contains opponent &&
    link.attackReactionCount == 2 && hit.pendingTriggers.isEmpty &&
    hit.zone (.player payer .deck) == [ownLast] && hit.zone (.player opponent .deck) == [theirLast]

#guard firstReactionByEachHero == some true

end FabTest.ReactionCountSimulations
