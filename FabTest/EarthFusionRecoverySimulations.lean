module

import FabCards.ELE
import FabTest.CruSimulationFixtures
meta import FabCards.ELE
meta import FabTest.CruSimulationFixtures

namespace FabTest.EarthFusionRecoverySimulations

open Fab FabTest.CruSimulationFixtures

private def material := FabCards.ELE.ELE_128_R
private def attack := FabCards.WTR.WTR_203_R
private def nonAttack := FabCards.ELE.ELE_137_R
private def other := FabCards.WTR.WTR_206_R

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, material, attack, nonAttack, other, FabCards.ELE.ELE_213]⟩
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase
      pending := [.priority payer 0] }
  ((s.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 1, resources := 8 }

private def startAttack (s : GameState) (card : CardDef) (fuse : Bool) : Option GameState := do
  let (s, choice) ← placeInHand s payer material
  let (s, source) ← placeInHand s payer card
  let answer := if fuse then [Action.mk (.player payer) (.pickHandCostCard choice)] else []
  runActions s ([⟨.player payer, .playCard source⟩, ⟨.player payer, .pickMay fuse⟩] ++ answer ++ passBoth)

private def hit (s : GameState) (card : CardDef) (fuse : Bool) : Option GameState := do
  let started ← startAttack s card fuse
  let defending ← runActions started passBoth
  runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def resolveHitTrigger (s : GameState) (fused : Bool) : Option GameState :=
  match s.pendingTriggers with
  | [trigger] =>
    if !fused then none else runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  | [] => if fused then none else some s
  | _ => none

private def entangle (card : CardDef) (fuse : Bool) : Option Bool := do
  let afterHit ← hit (board card) card fuse
  let after ← resolveHitTrigger afterHit fuse
  let statuses := (after.activeEffects.filter (·.target == .nextAttackBy opponent)).map (·.waitsForNextTurn)
  let upcoming := { after with
    turn := after.turn + 1, active := some opponent, combat := none,
    pending := [.priority opponent 0] }
  let ready := upcoming.startTurnEffects.setPool opponent { actionPoints := 1, resources := 4 }
  let (ready, id) ← placeInHand ready opponent attack
  let played ← runActions ready (⟨.player opponent, .playCard id⟩ :: passBoth.reverse)
  let link ← played.combat.bind CombatChain.activeLink?
  return statuses == (if fuse then [true] else []) &&
    linkAttackPower played link == (attack.front.power.getD 0).toNat - (if fuse then 2 else 0) &&
    !played.activeEffects.any (·.target == .nextAttackBy opponent)

#guard [FabCards.ELE.ELE_013_R, FabCards.ELE.ELE_014_Y, FabCards.ELE.ELE_015_B].all fun card =>
  entangle card false == some true && entangle card true == some true

private def mulch (card : CardDef) (fuse : Bool) : Option Bool := do
  let (withHorizon, _) ← placeCard (board card) opponent .head FabCards.ELE.ELE_213
  let (s, kept) ← placeCard withHorizon opponent .arsenal attack
  let (s, chosen) ← placeCard s opponent .arsenal nonAttack
  let (given, top) ← placeCard s opponent .deck other
  let afterHit ← hit given card fuse
  let after ← resolveHitTrigger afterHit fuse
  let choose : Action := ⟨.player payer, .pickShuffleCard (some kept)⟩
  let result ← if fuse then runActions after [choose, ⟨.player payer, .pickShuffleCard none⟩] else some after
  let deck := result.zone (.player opponent .deck)
  return (legalActions after).contains choose == fuse && deck.head? == some top &&
    (result.zone (.player opponent .arsenal)).contains chosen &&
    (result.zone (.player opponent .arsenal)).contains kept == !fuse &&
    (deck.getLast?.bind result.cardDefOf?).any (·.id == if fuse then attack.id else other.id)

#guard [FabCards.ELE.ELE_019_R, FabCards.ELE.ELE_020_Y, FabCards.ELE.ELE_021_B].all fun card =>
  mulch card false == some true && mulch card true == some true

private def recovery (card : CardDef) (fuse arcane accept : Bool) : Option Bool := do
  let s := board card
  let s := { s with arcaneDamageThisTurn := if arcane then
    [{ controller := payer, source := ⟨0⟩, target := opponent, amount := 1 }] else [] }
  let (s, top) ← placeCard s payer .deck other
  let (s, first) ← placeCard s payer .graveyard attack
  let (s, second) ← placeCard s payer .graveyard nonAttack
  let after ← startAttack s card fuse
  let triggers := after.pendingTriggers
  let expected := (if fuse then 1 else 0) + (if arcane then 1 else 0)
  let initialized ← if expected == 0 then some after else
    runActions after (⟨.player payer, .pickTriggerStart payer⟩ ::
      triggers.map (fun trigger => ⟨.player payer, .pickTrigger trigger.id⟩))
  let resolve := fun (current : GameState) (_ : Nat) => do
    let selecting ← runActions current passBoth
    let legal := legalActions selecting
    let choices := [first, second].filter fun id =>
      legal.contains ⟨.player payer, .pickShuffleCard (some id)⟩
    let [choice] := choices | none
    let confirm := ⟨.player payer, .pickShuffleCard none⟩
    runActions selecting ((if accept then [⟨.player payer, .pickShuffleCard (some choice)⟩] else []) ++ [confirm])
  let finished ← (List.range expected).foldlM resolve initialized
  let deck := finished.zone (.player payer .deck)
  let graves := finished.zone (.player payer .graveyard)
  return triggers.length == expected && deck.head? == some top &&
    deck.length == 1 + (if accept then expected else 0) &&
    graves.contains first == !(accept && fuse) && graves.contains second == !(accept && arcane)

#guard [FabCards.ELE.ELE_079_R, FabCards.ELE.ELE_080_Y, FabCards.ELE.ELE_081_B].all fun card =>
  [false, true].all fun fuse => [false, true].all fun arcane => [false, true].all fun accept =>
    recovery card fuse arcane accept == some true

end FabTest.EarthFusionRecoverySimulations
