module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrChainCardSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVR

private def board (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 40).setLife opponent 40).setPool payer { resources := 6, actionPoints := 5 }

private def strike (id : String) (power : Int) : CardDef :=
  { id := ⟨id⟩
    front := { name := id, types := [.action], subtypes := [.attack], power := some power,
               defense := some 8, cost := some { actionPoints := 1 }, keywords := [.goAgain] } }

private def enterAttack (s : GameState) (card : ObjId) : Option GameState :=
  runActions s (⟨.player payer, .playCard card⟩ :: (passBoth ++ passBoth))

private def finishAttack (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))

private def hundred (color : CardDef) (preceded : Bool) : Option Bool := do
  let prior := EVR_042_Y
  let filler := strike "Test unrelated preceding attack" 2
  let (firstState, first) ← placeInHand (board [prior, color, filler]) payer prior
  let (secondState, second) ← placeInHand firstState payer (if preceded then prior else filler)
  let (ready, third) ← placeInHand secondState payer color
  let firstLink ← enterAttack ready first >>= finishAttack
  let secondLink ← enterAttack firstLink second >>= finishAttack
  let thirdLink ← enterAttack secondLink third
  let link ← thirdLink.combat.bind CombatChain.activeLink?
  let base ← color.front.power
  return linkAttackPower thirdLink link == (base + if preceded then 2 else 0).toNat &&
    linkHasKeyword thirdLink link .goAgain

#guard [EVR_041_R, EVR_042_Y, EVR_043_B].all (fun card =>
  [true, false].all (fun preceded => hundred card preceded == some true))

private def spring (hit : Bool) : Option Bool := do
  let low := strike "Test small attacker with bonus" 2
  let high := strike "Test ineligible attacker" 3
  let (stocked, _) ← placeCard (board [low, high, EVR_039_Y]) payer .deck low
  let (stocked, _) ← placeCard stocked payer .deck high
  let (holdingLow, small) ← placeInHand stocked payer low
  let (holdingHigh, big) ← placeInHand holdingLow payer high
  let (holdingSpring, spring) ← placeInHand holdingHigh payer EVR_039_Y
  let (ready, defender) ← placeInHand holdingSpring opponent low
  let lowAttack ← enterAttack ready small
  let bonusSrc ← lowAttack.combat.bind CombatChain.activeLink? >>= (·.attack)
  let powered := applyChainLinkMod lowAttack payer bonusSrc [] .self_ (.addPower (.const 3)) .thisChainLink
  let afterSmall ← finishAttack powered
  let afterBig ← enterAttack afterSmall big >>= finishAttack
  let defending ← enterAttack afterBig spring
  let guarded ← if hit then some defending else runActions defending [⟨.player opponent, .defendCard defender⟩]
  let dealt ← runActions guarded (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let finished ← if hit then resolveSingleTrigger dealt else some dealt
  return dealt.pendingTriggers.length == (if hit then 1 else 0) &&
    (finished.zone (.player payer .hand)).length == (if hit then 1 else 0)

#guard [true, false].all (fun hit => spring hit == some true)

private def orderCloseTrigger (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]

private def swing (hit : Bool) : Option Bool := do
  let guard := strike "Test Swing Big defender" 2
  let quicken := FabCards.WTR.WTR_225
  let (stock, attack) ← placeInHand (board [EVR_002_R, quicken, guard]) payer EVR_002_R
  let (ready, block) ← placeInHand stock opponent guard
  let attacking ← enterAttack ready attack
  let defended ← if hit then some attacking else runActions attacking [⟨.player opponent, .defendCard block⟩]
  let resolved ← runActions defended (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let closing ← runActions resolved (passBoth ++ passBoth)
  let finished ← if hit then some closing else orderCloseTrigger closing
  return closing.pendingTriggers.length == (if hit then 0 else 1) &&
    (finished.zone (.player opponent .permanent)).any (fun id => (finished.cardDefOf? id).any (·.id == quicken.id)) == !hit

#guard [true, false].all (fun hit => swing hit == some true)

private def aura (name : String) (properClass : Bool) (cost : Nat) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.aura], cost := some { resources := cost },
               supertypes := if properClass then [.class_ .illusionist] else [.generic] } }

private def mirage (card : CardDef) (destroyed accepts : Bool) : Option Bool := do
  let blocker := strike "Test Coalescence Mirage defender" (if destroyed then 6 else 5)
  let able := aura "Test eligible aura" true 0
  let costly := aura "Test costly aura" true 1
  let neutral := aura "Test generic aura" false 0
  let (holdingAttack, attack) ← placeInHand (board [card, blocker, able, costly, neutral]) payer card
  let (holdingAura, prize) ← placeInHand holdingAttack payer able
  let (holdingCostly, high) ← placeInHand holdingAura payer costly
  let (holdingNeutral, other) ← placeInHand holdingCostly payer neutral
  let (ready, defendWith) ← placeInHand holdingNeutral opponent blocker
  let attackPhase ← enterAttack ready attack
  let defending ← runActions attackPhase [⟨.player opponent, .defendCard defendWith⟩]
  let after ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  if !destroyed then return after.pendingTriggers.isEmpty && (after.zone (.player payer .permanent)).isEmpty
  let choosing ← orderCloseTrigger after
  let action (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let allowed := (legalActions choosing).contains (action (some prize)) &&
    !(legalActions choosing).contains (action (some high)) &&
    !(legalActions choosing).contains (action (some other))
  let finished ← if accepts then runActions choosing [action (some prize), action none]
    else runActions choosing [action none]
  return allowed && (finished.zone (.player payer .permanent)).any
    (fun id => (finished.cardDefOf? id).any (·.id == able.id)) == accepts

#guard [EVR_144_R, EVR_145_Y, EVR_146_B].all fun card =>
  [true, false].all fun destroyed => [true, false].all fun accepts => mirage card destroyed accepts == some true

end FabTest.EvrChainCardSimulations
