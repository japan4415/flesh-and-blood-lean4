module

import FabDriver.DecisionProgress
meta import FabDriver.DecisionProgress

import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.SuperSlamTactics

open Fab FabCards FabCards.SUP FabTest.CruSimulationFixtures

private def cards : List CardDef :=
  [SUP_077_Y, SUP_081_R, SUP_083_Y, SUP_087_B, SUP_093_B, SUP_094_Y, SUP_133_Y, SUP_134_Y, SUP_215_R, SUP_216_B]

#guard cards.all CardDef.wfBool

private def attack : CardDef := {
  id := ⟨"Tactics fixture attack"⟩,
  front := {
    name := "Tactics fixture attack"
    types := [.action]
    subtypes := [.attack]
    power := some 6
    defense := some 3
    color := some .red
    cost := some { actionPoints := 1 } } }

private def small : CardDef :=
  { attack with
    id := ⟨"Tactics fixture small"⟩
    front := { attack.front with name := "Tactics fixture small", power := some 2, color := some .blue } }

private def hero : CardDef := {
  id := ⟨"Tactics fixture hero"⟩, front := { name := "Tactics fixture hero", types := [.hero] } }

private def board : GameState :=
  let initial : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [attack, small, hero, SUP_241, TCC.TCC_105, TCC.TCC_107]⟩
    active := some payer, phase := .actionPhase, turn := 6, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((initial.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 3, resources := 10 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩
private def play (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (act (.playCard id) :: passBoth)

private def truth (guessCorrect : Bool) : Option Bool := do
  let (s, viewed) ← placeCard board opponent .deck attack
  let (s, held) ← placeInHand s payer small
  let (s, _) ← placeInHand s payer small
  let (s, block) ← placeInHand s opponent SUP_077_Y
  let attacked ← play s attack
  let declaring ← runActions attacked passBoth
  let defended ← runActions declaring [other (.defendCard block), other .defendDone]
  let look ← resolveSingleTrigger defended
  let yes ← runActions look [other (.pickMay true)]
  let .chooseShuffleCards owner _ _ _ _ (some view) :: _ := yes.pending | none
  let color ← runActions yes [other (.pickShuffleCard none)]
  let guessed ← runActions color [other (.pickMode 0)]
  let (verified, events) ← (step 64 guessed (act (.pickMode (if guessCorrect then 0 else 1)))).toOption
  let .chooseShuffleCards viewer _ _ _ _ (some secondView) :: _ := verified.pending | none
  let finished ← runActions verified ([act (.pickShuffleCard none)] ++
    (if guessCorrect then [] else [act (.pickDiscardCard held)]))
  return owner == opponent && viewer == payer && view.viewedCards == some [viewed] &&
    secondView.viewedCards == some [viewed] && !events.any (fun | .revealed .. => true | _ => false) &&
    (finished.zone (.player payer .hand)).contains held == guessCorrect

private def bully (spend : Bool) : Option Bool := do
  let (s, _) ← placeInHand board opponent small
  let attacking ← play s SUP_081_R
  let choosing ← resolveSingleTrigger attacking
  let selected ← runActions choosing ([act (.pickMode (if spend then 1 else 0))] ++
    (if spend then [act (.pickMay true)] else []))
  return (selected.poolOf payer).resources == (if spend then 9 else 10) &&
    (selected.zone (.player opponent .banished)).length == (if spend then 1 else 0)

private def battered (armed : Bool) : Option Bool := do
  let s := createTokens board payer SUP_241.id (if armed then 3 else 2)
  let (s, _) ← placeInHand s opponent small
  let attack ← play s SUP_083_Y
  let intimidated ← resolveSingleTrigger attack
  let defending ← runActions intimidated passBoth
  let damaged ← runActions defending (other .defendDone :: passBoth ++ passBoth)
  let finished ← if armed then resolveSingleTrigger damaged else some damaged
  return activeAttackPower? intimidated == some (if armed then 4 else 1) &&
    (finished.zone (.player opponent .banished)).length == (if armed then 0 else 1) &&
    (finished.zone (.player opponent .graveyard)).length == (if armed then 1 else 0)

private def cheap (boo discard : Bool) : Option Bool := do
  let (s, recipient) ← placeCard board opponent .hero hero
  let (s, held) ← placeInHand s opponent small
  let (s, _) ← placeInHand s opponent small
  let (s, source) ← placeInHand s payer SUP_094_Y
  let state := { s with crowdResponsesThisTurn := if boo then [(payer, .boo)] else [] }
  let playInstant := act (.playCard source true)
  if !boo then return !(legalActions state).contains playInstant
  let waiting ← runActions state ([playInstant, act (.pickHeroTarget opponent)] ++ passBoth)
  let chosen ← runActions waiting ([other (.pickMode (if discard then 1 else 0))] ++
    if discard then [other (.pickDiscardCard held)] else [])
  return (s.locate recipient).isSome &&
    chosen.lifeOf opponent == (if discard then 20 else 18) &&
    (chosen.poolOf payer).actionPoints == 3

private def smash : Option Bool := do
  let (s, block) ← placeInHand board opponent small
  let attacking ← play s SUP_133_Y
  let defending ← runActions attacking passBoth
  let declared ← runActions defending [other (.defendCard block)]
  let link ← declared.combat.bind CombatChain.activeLink?
  let defender ← link.defending.head?
  let target := ModScope.obj (.declared defender)
  let increased := applyChainLinkMod declared opponent ⟨0⟩ [] target (.addDefense (.const 3)) .thisChainLink
  let lowered := applyChainLinkMod declared opponent ⟨0⟩ [] target (.addDefense (.const (-1))) .thisChainLink
  return cardDefenseOnLink increased link defender == 3 && cardDefenseOnLink lowered link defender == 2

private def song : Option Bool := do
  let (s, low) ← placeCard board payer .deck small
  let (s, high) ← placeCard s payer .deck attack
  let (s, source) ← placeInHand s payer SUP_134_Y
  let announced ← runActions s [act (.playCard source), act .pass]
  let (reorder, reveals) ← (step 64 announced (other .pass)).toOption
  let chosen ← runActions reorder [act (.pickShuffleCard (some low)), act (.pickShuffleCard (some high))]
  let resolved ← if (legalActions chosen).contains (act (.pickShuffleCard none)) then
    runActions chosen [act (.pickShuffleCard none)] else some chosen
  let next ← play resolved small
  return reveals.contains (.revealed payer low small.id) && reveals.contains (.revealed payer high attack.id) &&
    resolved.zone (.player payer .deck) == [low, high] && activeAttackPower? next == some 3

private def cutting : Option Bool := do
  let s := createTokens board opponent TCC.TCC_105.id 2
  let s := createTokens s opponent TCC.TCC_107.id 1
  let attacked ← play s SUP_215_R
  let modes ← resolveSingleTrigger attacked
  let choose ← runActions modes [act (.pickMode 2), act (.pickMay true)]
  let initial ← match choose.pending with
    | .chooseModal _ _ _ _ options _ :: _ => some options
    | _ => none
  let firstIndex ← initial.findIdx? fun
    | .prim (.destroyCards _ (.namedAuraTokensForAttack _ [id])) => (s.cardDefOf? id).any (·.id == TCC.TCC_105.id)
    | _ => false
  let some (.selection 0 2 true targets) := FabDriver.decisionProgress choose payer [] | none
  guard (targets.length == 3 && (FabDriver.decisionProgress choose opponent []).isNone)
  let first ← runActions choose [act (.pickMode firstIndex)]
  let some (.selection 1 2 true [_]) := FabDriver.decisionProgress first payer [] | none
  let .chooseModal _ _ _ _ remaining _ :: _ := first.pending | none
  let secondIndex ← remaining.findIdx? fun
    | .prim (.destroyCards _ (.namedAuraTokensForAttack _ [_, id])) => (s.cardDefOf? id).any (·.id == TCC.TCC_107.id)
    | _ => false
  let done ← runActions first [act (.pickMode secondIndex)]
  return remaining.length == 1 && (done.poolOf payer).resources == 8 &&
    (done.zone (.player opponent .permanent)).length == 1 && activeAttackPower? done == some 6

private def overcrowded : Option Bool := do
  let s := createTokens board payer SUP_241.id 2
  let s := createTokens s opponent SUP_241.id 1
  let s := createTokens s opponent TCC.TCC_107.id 1
  let attacked ← play s SUP_216_B
  let done ← resolveSingleTrigger attacked
  let id ← done.combat.bind (fun chain => chain.activeLink?.bind ChainLink.attack)
  return activeAttackPower? done == some 3 && (done.characteristics id).any (·.defense == some 4)

#guard truth true == some true
#guard truth false == some true
#guard bully true == some true
#guard bully false == some true
#guard battered true == some true
#guard battered false == some true
#guard cheap false false == some true
#guard cheap true false == some true
#guard cheap true true == some true
#guard smash == some true
#guard song == some true
#guard cutting == some true
#guard overcrowded == some true

end FabTest.SuperSlamTactics
