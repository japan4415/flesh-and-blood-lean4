module

import FabCards.HVY
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.ClashRevealedWinnerSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef :=
  { id := ⟨"clash-reward-hero"⟩, front := { name := "Fixture hero", types := [.hero] } }

private def attack : CardDef :=
  { id := ⟨"clash-reward-attack"⟩, front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack],
      cost := some { actionPoints := 1 }, power := some 5 } }

private def otherCard (power : Int) : CardDef :=
  { id := ⟨"clash-reward-other"⟩, front := { name := "Fixture reveal", types := [.action], power := some power } }

private def board (cards : List CardDef) : Option GameState := do
  let start : GameState := {
    config := .ccDuel, cards := ⟨[hero, attack, TCC.TCC_105, TCC.TCC_107] ++ cards⟩,
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let alive := ((start.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 1 }
  let (s, _) ← placeCard alive payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  return s

private def resolveTrigger (state : GameState) : Option (GameState × List Event) := do
  let [trigger] ← some state.pendingTriggers | none
  let waiting ← runActions state [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player trigger.controller, .pickTrigger trigger.id⟩, ⟨.player payer, .pass⟩]
  (step 64 waiting ⟨.player opponent, .pass⟩).toOption

private def runClash (card : CardDef) (winner : PlayerId) (winning : Bool) :
    Option (GameState × Bool) := do
  let loser := if winner == payer then opponent else payer
  let value ← card.front.power
  let other := otherCard (if winning then value - 1 else value)
  let s ← board [card, other]
  let (s, reveal) ← placeCard s winner .deck card
  let (s, remaining) ← placeCard s loser .deck other
  let (wait, events) ← (advance 64 { s with pending := [
    .run payer ⟨0⟩ false [] [.prim (.clash (.seated opponent) (.winnerToken TCC.TCC_105.id))],
    .flushTriggers, .priority payer 0] } []).toOption
  let resolved ← if winning then (resolveTrigger wait).map Prod.fst else some wait
  let correct := events.contains (.clashWonWith winner loser reveal) == winning &&
    (resolved.zone (.player winner .deck)) == [reveal] &&
    (resolved.zone (.player loser .deck)) == [remaining] && resolved.pendingTriggers.isEmpty
  return (resolved, correct)

private def token (card reward : CardDef) : Option Bool := do
  let (s, exact) ← runClash card opponent true
  let count := if reward.id == TCC.TCC_105.id then 2 else 1
  return exact && controlledPermanentCount s opponent reward.id == count

#guard [HVY.HVY_077_R, HVY.HVY_078_Y, HVY.HVY_079_B].all fun card => token card TCC.TCC_105 == some true
#guard [HVY.HVY_080_R, HVY.HVY_081_Y, HVY.HVY_082_B].all fun card => token card TCC.TCC_107 == some true

private def cheers (card : CardDef) : Option Bool := do
  let (s, exact) ← runClash card payer true
  let (tie, noWin) ← runClash card payer false
  return exact && noWin && s.crowdResponsesThisTurn.contains (payer, .cheer) &&
    !tie.crowdResponsesThisTurn.contains (payer, .cheer)

#guard [SUP.SUP_043_R, SUP.SUP_044_Y, SUP.SUP_045_B].all fun card => cheers card == some true

private def backhand (card : CardDef) : Option Bool := do
  let (s, exact) ← runClash card opponent true
  return exact && s.lifeOf payer == 24 && s.lifeOf opponent == 25

#guard [SUP.SUP_161_R, SUP.SUP_162_Y, SUP.SUP_163_B].all fun card => backhand card == some true

private def stonewall (win : Bool) : Option Bool := do
  let card := HVY.HVY_052
  let weak := otherCard 2
  let strong := otherCard 6
  let strong := { strong with id := ⟨"clash-reward-strong"⟩ }
  let s ← board [card, strong, weak]
  let (s, _) ← placeCard s payer .deck (if win then weak else strong)
  let (s, _) ← placeCard s opponent .deck (if win then strong else weak)
  let (s, defense) ← placeCard s opponent .weapon card
  let (s, attackId) ← placeInHand s payer attack
  let begun ← runActions s (⟨.player payer, .playCard attackId⟩ :: (passBoth ++ passBoth))
  let defended ← runActions begun [⟨.player opponent, .defendCard defense⟩, ⟨.player opponent, .defendDone⟩]
  let (resolved, _) ← resolveTrigger defended
  let defenseAt (state : GameState) := (state.characteristics defense).bind DerivedChars.defense
  return defenseAt resolved == (defenseAt defended).map (· + if win then 1 else 0)

#guard stonewall true == some true
#guard stonewall false == some true

end FabTest.ClashRevealedWinnerSimulations
