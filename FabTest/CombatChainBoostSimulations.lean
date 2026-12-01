module

import FabCards.CRU
import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.CRU
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.CombatChainBoostSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def opener : CardDef :=
  { id := ⟨"chain-boost-opener"⟩
    front := {
      name := "Fixture opener", types := [.action], subtypes := [.attack]
      power := some 2, defense := some 3, cost := some { actionPoints := 1 }
      keywords := [.boost, .goAgain] } }

private def deckCard : CardDef :=
  { id := ⟨"chain-boost-deck"⟩
    front := {
      name := "Fixture deck card", types := [.action], defense := some 3
      cost := some { actionPoints := 1 } } }

private def board (cards : List CardDef) : GameState :=
  let state : GameState :=
    { config := .ccDuel, cards := ⟨opener :: deckCard :: cards⟩, active := some payer, turn := 4,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((state.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 10 }

private def opened (cards : List CardDef) (boosted : Bool) : Option GameState := do
  let (start, _) ← placeCard (board cards) payer .deck deckCard
  let (start, id) ← placeInHand start payer opener
  let paid ← runActions start [⟨.player payer, .playCard id⟩, ⟨.player payer, .pickMay boosted⟩]
  let defending ← runActions paid (passBoth ++ passBoth)
  runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))

private def chainStrength (card : CardDef) (boosted closeFirst dominates : Bool) : Option Bool := do
  let started ← opened [card] boosted
  let start := if closeFirst then
      { (closeCombatChainStep started).1 with pending := [.priority payer 0] }
    else started
  let (start, id) ← placeInHand start payer card
  let (start, blocker) ← placeInHand start opponent deckCard
  let (start, other) ← placeInHand start opponent deckCard
  let entered ← runActions start (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))
  let defended ← runActions entered [⟨.player opponent, .defendCard blocker⟩]
  let link ← defended.combat.bind CombatChain.activeLink?
  let onChain := boosted && !closeFirst
  let printed := clampNonNeg (card.front.power.getD 0)
  let expected := printed + if onChain && !dominates then 1 else 0
  return linkAttackPower defended link == expected &&
    linkHasKeyword defended link .dominate == (dominates && onChain) &&
    canDefendWith defended link opponent other == !(dominates && onChain) &&
    defended.boostsThisTurn.count payer == (if boosted then 1 else 0)

#guard [CRU.CRU_112_R, CRU.CRU_113_Y, CRU.CRU_114_B].all fun card =>
  chainStrength card true false false == some true &&
    chainStrength card true true false == some true &&
    chainStrength card false false false == some true

#guard [EVR.EVR_076_R, EVR.EVR_077_Y, EVR.EVR_078_B].all fun card =>
  chainStrength card true false true == some true &&
    chainStrength card true true true == some true &&
    chainStrength card false false true == some true

private def lookAhead (card : CardDef) (priorBoost ownBoost : Bool) : Option Bool := do
  let start ← opened [card] priorBoost
  let (start, first) ← placeCard start payer .deck deckCard
  let (start, second) ← placeCard start payer .deck deckCard
  let (start, third) ← placeCard start payer .deck deckCard
  let (start, id) ← placeInHand start payer card
  let paid ← runActions start [⟨.player payer, .playCard id⟩, ⟨.player payer, .pickMay ownBoost⟩]
  let entered ← runActions paid passBoth
  let [trigger] ← some entered.pendingTriggers | none
  let stack ← runActions entered [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  let resolved ← runActions stack passBoth
  let count := (if priorBoost then 1 else 0) + (if ownBoost then 1 else 0)
  return match resolved.pending.head? with
    | some (.chooseOpt player top remaining _) =>
      player == payer && count > 0 &&
        top == (if ownBoost then second else third) &&
        remaining.length + 1 == count &&
        (if count == 2 then remaining == [first] else remaining.isEmpty)
    | _ => count == 0

#guard [EVR.EVR_079_R, EVR.EVR_080_Y, EVR.EVR_081_B].all fun card =>
  [false, true].all fun prior => [false, true].all fun own =>
    lookAhead card prior own == some true

end FabTest.CombatChainBoostSimulations
