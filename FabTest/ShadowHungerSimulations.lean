module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.ShadowHungerSimulations

open Fab FabTest.CruSimulationFixtures

private def demon := FabCards.IAR.Meta.IAR_221_meta
private def gem := FabCards.IAR.IAR_000
private def summoning := FabCards.IAR.IAR_037_B
private def weak := FabCards.WTR.WTR_203_R

private def six : CardDef :=
  { weak with id := ⟨"shadow-hunger-six-fixture"⟩, front := { weak.front with power := some 6 } }

private def expensive : CardDef :=
  { weak with
    id := ⟨"shadow-hunger-pitch-fixture"⟩
    front := { weak.front with cost := some { actionPoints := 1, resources := 3 } } }

private def board (source : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[demon, gem, summoning, weak, six, expensive, source]⟩,
      active := some payer, turn := 4, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 22).setLife opponent 26).setPool payer { resources := 8, actionPoints := 1 }

private def play (oid : ObjId) : Action := ⟨.player payer, .playCard oid⟩

private def resolveTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def staticAfterAttack (card : CardDef) (powerReward strong : Bool) : Option Bool := do
  let (s, top) ← placeCard (board card) payer .deck (if strong then six else weak)
  let (s, id) ← placeInHand s payer card
  let attacks ← runActions s (play id :: passBoth)
  let resolved ← resolveTrigger attacks
  let link ← resolved.combat.bind CombatChain.activeLink?
  let base := (card.front.power.getD 0).toNat
  return (resolved.locate top).isNone && (resolved.zone (.player payer .banished)).length == 1 &&
    resolved.banishedSixPowerThisTurn.contains payer == strong &&
    linkAttackPower resolved link == base + (if strong && powerReward then 2 else 0) &&
    linkHasKeyword resolved link .goAgain == (strong && !powerReward)

#guard [true, false].all fun strong =>
  [FabCards.IAR.IAR_023_R, FabCards.IAR.IAR_024_Y, FabCards.IAR.IAR_025_B].all
    (fun card => staticAfterAttack card true strong == some true) &&
  [FabCards.IAR.IAR_026_R, FabCards.IAR.IAR_027_Y, FabCards.IAR.IAR_028_B].all
    (fun card => staticAfterAttack card false strong == some true)

private def connect (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def createOnHit (card : CardDef) (rumbling strong : Bool) : Option Bool := do
  let (s, _) ← placeCard (board card) payer .deck (if strong then six else weak)
  let origin ← if rumbling then
    ((advance 64 { s with pending :=
      [.run payer ⟨0⟩ false [] [.prim (.banishTopDeck .controller 1 false)], .priority payer 0] } []).toOption).map Prod.fst
    else some s
  let (ready, id) ← placeInHand origin payer card
  let attack ← runActions ready (play id :: passBoth)
  let defending ← if rumbling then runActions attack passBoth else do
    let done ← resolveTrigger attack
    runActions done passBoth
  let hit ← connect defending
  let eligible := strong || !rumbling
  let finished ← if eligible then resolveTrigger hit else some hit
  let link ← finished.combat.bind CombatChain.activeLink?
  return controlledPermanentCount finished payer demon.id == (if eligible then 1 else 0) &&
    linkHasKeyword finished link .goAgain == (strong && rumbling)

#guard [true, false].all fun strong =>
  [FabCards.IAR.IAR_014_R, FabCards.IAR.IAR_015_Y, FabCards.IAR.IAR_016_B].all
    (fun card => createOnHit card true strong == some true) &&
  [FabCards.IAR.IAR_017_R, FabCards.IAR.IAR_018_Y, FabCards.IAR.IAR_019_B].all
    (fun card => createOnHit card false strong == some true)

private def summon (qualified : Bool) : Option Bool := do
  let base := board weak
  let (s, _) ← placeCard base payer .deck (if qualified then six else weak)
  let (banished, _) ← (advance 64 { s with pending :=
    [.run payer ⟨0⟩ false [] [.prim (.banishTopDeck .controller 1 false)], .priority payer 0] } []).toOption
  let (s, id) ← placeInHand banished payer summoning
  let finish ← runActions s (play id :: passBoth)
  return controlledPermanentCount finish payer demon.id == (if qualified then 1 else 0) &&
    (finish.poolOf payer).actionPoints == 1

#guard [true, false].all fun qualified => summon qualified == some true

private def gemPayment : Option Bool := do
  let base := board weak
  let (s, source) ← placeInHand (base.setPool payer { actionPoints := 1 }) payer expensive
  let (s, cost) ← placeInHand s payer gem
  let (ready, _) ← (step 64 s (play source)).toOption
  let paid ← runActions ready [⟨.player payer, .pitchCard cost⟩]
  let finished ← resolveTrigger paid
  return finished.lifeOf payer == 21 && (finished.poolOf payer).resources == 1 &&
    finished.zone (.player payer .pitch) != []

#guard gemPayment == some true

private def gloomblade (zone : ZoneKind) : Option Bool := do
  let card := if zone == .hand then FabCards.IAR.IAR_115_R else FabCards.IAR.IAR_116_R
  let (s, target) ← placeCard (board card) opponent zone six
  let (s, attacker) ← placeInHand s payer card
  let defending ← runActions s (play attacker :: (passBoth ++ passBoth))
  let hit ← connect defending
  let choosing ← resolveTrigger hit
  let select (id : Option ObjId) : Action := ⟨.player opponent, .pickShuffleCard id⟩
  let resolved ← runActions choosing [select (some target), select none]
  let [banished] := resolved.zone (.player opponent .banished) | none
  return !(legalActions choosing).contains (select none) &&
    (resolved.cardDefOf? banished).any (·.id == six.id)

#guard gloomblade .hand == some true
#guard gloomblade .arsenal == some true

end FabTest.ShadowHungerSimulations
