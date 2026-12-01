module

import FabCards.CRU
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.CRU
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.NextBoostRewardSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def follower : CardDef :=
  { id := ⟨"next-boost-follower"⟩
    front := {
      name := "Boost follower", types := [.action], subtypes := [.attack]
      keywords := [.boost, .goAgain], power := some 2, cost := some { actionPoints := 1 } } }

private def supply : CardDef :=
  { id := ⟨"next-boost-supply"⟩
    front := { name := "Non-Mechanologist supply", types := [.action], pitch := some 3 } }

private def reward : EffectTarget := .nextAttackWithCost .boost

private def board (source : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[source, follower, supply]⟩, active := some payer, turn := 5,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 5, resources := 10 }

private def choosePlay (id : ObjId) (boost : Bool) : List Action :=
  [⟨.player payer, .playCard id⟩, ⟨.player payer, .pickMay boost⟩]

private def trigger (s : GameState) : Option GameState := do
  let [pending] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger pending.id⟩] ++ passBoth)

private def hasReward (s : GameState) : Bool :=
  s.activeEffects.any (·.target == reward)

private def prepare (card : CardDef) (onAttack : Bool) : Option GameState := do
  let (s, top) ← placeCard (board card) payer .deck supply
  let (s, first) ← placeInHand s payer card
  let entered ← runActions s (choosePlay first false ++ passBoth)
  let attacking ← if onAttack then trigger entered else some entered
  let defending ← runActions attacking passBoth
  let prior ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let finished ← if onAttack then some prior else trigger prior
  let settled ← if (finished.combat.map (·.step)) == some .resolution then some finished
    else runActions finished passBoth
  if hasReward settled && settled.zone (.player payer .deck) == [top] then some settled else none

private def applied (card : CardDef) (onAttack : Bool) (power : Nat)
    (dominate boosted closed : Bool) : Option Bool := do
  let start ← prepare card onAttack
  let start := if closed then { (closeCombatChainStep start).1 with pending := [.priority payer 0] }
    else start
  let (start, id) ← placeInHand start payer follower
  let played ← runActions start (choosePlay id boosted)
  let [layer] := played.zone .stack | none
  let payment ← played.layerMeta.get? layer.n
  let next ← runActions played passBoth
  let link ← next.combat.bind CombatChain.activeLink?
  let eligible := boosted && !closed
  return payment.boostBanishedForPlay == (if boosted then [supply.front] else []) &&
    linkAttackPower next link == 2 + (if eligible then power else 0) &&
    linkHasKeyword next link .dominate == (dominate && eligible) &&
    linkHasKeyword next link .goAgain &&
    hasReward next == (!boosted && !closed)

#guard [CRU.CRU_106_R, CRU.CRU_107_Y, CRU.CRU_108_B].all fun card =>
  applied card false 0 true true false == some true &&
  applied card false 0 true false false == some true &&
  applied card false 0 true true true == some true

#guard [CRU.CRU_109_R, CRU.CRU_110_Y, CRU.CRU_111_B].all fun card =>
  applied card false 3 false true false == some true

#guard applied PEN.PEN_066_B true 2 false true false == some true

end FabTest.NextBoostRewardSimulations
