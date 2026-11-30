module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.FragmentSimulations

open Fab FabTest.CruSimulationFixtures

private def blocker (defense : Int) : CardDef :=
  { id := ⟨"fragment-defender-" ++ toString defense⟩
    front := { name := "Defense fixture", types := [.block], defense := some defense } }

private def reaction : CardDef :=
  { id := ⟨"fragment-defense-reaction"⟩
    front :=
      { name := "Defense reaction fixture"
        types := [.defenseReaction]
        cost := some {}
        defense := some 2 } }

private def board (card : CardDef) : GameState :=
  let first : GameState :=
    { config := .ccDuel
      cards := ⟨[card, blocker 0, blocker 1, blocker 2, blocker 3, reaction,
        FabCards.OMN.OMN_203, FabCards.ELE.ELE_110]⟩
      active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent]
      pending := [.priority payer 0] }
  ((first.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 8 }

private def resolveTriggers : Nat → GameState → List Event → Option (GameState × List Event)
  | 0, _, _ => none
  | n + 1, s, events => do
    let choice := (legalFrameActions s).find? fun action =>
      match action.kind with
      | .pickTriggerStart start => start == payer
      | .pickTrigger .. => true
      | .pass => !(s.zone .stack).isEmpty
      | _ => false
    if let some action := choice then
      let (next, emitted) ← (step 64 s action).toOption
      resolveTriggers n next (events ++ emitted)
    else some (s, events)

private inductive Reward where
  | noReward | life | resource | arcane | goAgain | token (id : CardId)

private def attackAndDefend (card : CardDef) (defense : List Int) :
    Option (GameState × GameState × List Event) := do
  let (start, held) ← placeInHand (board card) payer card
  let (start, defenders) ← defense.foldlM (fun (s, ids) power => do
    let (s, id) ← placeInHand s opponent (blocker power)
    some (s, ids ++ [id])) (start, [])
  let attack ← runActions start (⟨.player payer, .playCard held⟩ :: (passBoth ++ passBoth))
  let defending ← runActions attack
    (defenders.map (fun id => ⟨.player opponent, .defendCard id⟩) ++ [⟨.player opponent, .defendDone⟩])
  let (resolved, events) ← resolveTriggers 40 defending []
  some (attack, resolved, events)

private def fragment (card : CardDef) (defense : List Int) (reward : Reward) : Option Bool := do
  let (attacked, resolved, events) ← attackAndDefend card defense
  let link ← resolved.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let count := defense.countP (fun amount => decide (2 ≤ amount))
  let rewardOk := match reward with
    | .noReward => true
    | .life => resolved.lifeOf payer == 30 + Int.ofNat count
    | .resource => (resolved.poolOf payer).resources == (attacked.poolOf payer).resources + count
    | .arcane => resolved.lifeOf opponent == 30 - Int.ofNat count
    | .goAgain => linkHasKeyword resolved link .goAgain == (count > 0)
    | .token id => controlledPermanentCount resolved payer id == count
  return events.count (.fragmented source payer opponent) == count &&
    resolved.pendingTriggers.isEmpty && linkAttackPower resolved link ==
      (card.front.power.getD 0).toNat - (2 * count) && rewardOk

#guard fragment FabCards.OMN.OMN_007_R [0, 1, 2, 3] .life == some true
#guard fragment FabCards.OMN.OMN_008_R [1, 3] (.token FabCards.ELE.ELE_110.id) == some true
#guard [FabCards.OMN.OMN_009_R, FabCards.OMN.OMN_010_Y, FabCards.OMN.OMN_011_B].all fun card =>
  fragment card [1, 2] .arcane == some true
#guard [FabCards.OMN.OMN_018_R, FabCards.OMN.OMN_019_Y, FabCards.OMN.OMN_020_B].all fun card =>
  fragment card [2] .goAgain == some true && fragment card [1] .goAgain == some true
#guard [FabCards.OMN.OMN_021_R, FabCards.OMN.OMN_022_Y, FabCards.OMN.OMN_023_B].all fun card =>
  fragment card [2, 2] .resource == some true
#guard [FabCards.OMN.OMN_024_R, FabCards.OMN.OMN_025_Y, FabCards.OMN.OMN_026_B].all fun card =>
  fragment card [1, 2, 3] (.token FabCards.OMN.OMN_203.id) == some true
#guard [FabCards.OMN.OMN_044_R, FabCards.OMN.OMN_045_Y, FabCards.OMN.OMN_046_B].all fun card =>
  fragment card [2] .noReward == some true
#guard fragment FabCards.OMN.OMN_004_R [2] .noReward == some true

private def defenseReactionFragment : Option Bool := do
  let card := FabCards.OMN.OMN_007_R
  let (s, source) ← placeInHand (board card) payer card
  let (s, held) ← placeInHand s opponent reaction
  let s ← runActions s (⟨.player payer, .playCard source⟩ :: (passBoth ++ passBoth))
  let window ← runActions s (⟨.player opponent, .defendDone⟩ :: passBoth ++ [⟨.player payer, .pass⟩])
  let queued ← runActions window (⟨.player opponent, .playCard held⟩ :: passBoth.reverse)
  let (resolved, events) ← resolveTriggers 20 queued []
  let link ← resolved.combat.bind CombatChain.activeLink?
  let attack ← link.attack
  return resolved.lifeOf payer == 31 && events.contains (.fragmented attack payer opponent) &&
    linkAttackPower resolved link == (card.front.power.getD 0).toNat - 2

#guard defenseReactionFragment == some true

end FabTest.FragmentSimulations
