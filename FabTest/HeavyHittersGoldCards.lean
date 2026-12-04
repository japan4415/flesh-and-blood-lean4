module

import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.HeavyHittersGoldCards

open Fab FabCards FabCards.HVY FabTest.CruSimulationFixtures

private def gold := DYN.DYN_243

private def strike : CardDef :=
  { id := ⟨"Gold fixture attack"⟩
    front :=
      { name := "Strike", types := [.action], subtypes := [.attack]
        cost := some { actionPoints := 1 }, power := some 2, defense := some 3 } }

private def board : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[HVY_059_Y, HVY_208_R, gold, HVY_051, strike]⟩
      turn := 4, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent]
      pending := [.priority payer 0] }
  ((initial.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def goldenSon (accept : Bool) : Option Bool := do
  let (s, alternativeGold) ← placeCard board payer .weapon HVY_051
  let (s, opposingGold) ← addObject s (.player opponent .permanent) (enteringToken s opponent gold.id false)
  let (s, attack) ← placeInHand s payer HVY_059_Y
  let offered ← runActions s [act (.playCard attack)]
  let accepted ← runActions offered [act (.pickMay accept)]
  let paid ← runActions accepted (if accept then [act (.pickObjectTarget alternativeGold)] else [])
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (legalActions offered).contains (act (.pickMay true)) &&
    !(legalActions accepted).contains (act (.pickObjectTarget opposingGold)) &&
    (attacking.poolOf payer).resources == 0 &&
    (attacking.zone (.player payer .weapon)).isEmpty == accept &&
    linkAttackPower attacking link == (if accept then 10 else 7) &&
    linkHasKeyword attacking link .overpower == accept

private def goldenClash : Option Bool := do
  let hero : CardDef := { id := ⟨"Gold fixture hero"⟩, front := { name := "Hero", types := [.hero] } }
  let starting := { board with cards := ⟨hero :: board.cards.cards⟩ }
  let (s, _) ← placeCard starting payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  let (s, revealed) ← placeCard s payer .deck HVY_059_Y
  let (s, _) ← placeCard s opponent .deck strike
  let clash := Effect.prim (.clash .opposingHero .loserDiscards)
  let (queued, events) ← (advance 64 {
    s with pending := [.run payer ⟨0⟩ false [] [clash], .flushTriggers, .priority payer 0] } []).toOption
  let finished ← resolveSingleTrigger queued
  return events.contains (.clashWonWith payer opponent revealed) &&
    (finished.zone (.player payer .deck)).contains revealed && controlledPermanentCount finished payer gold.id == 1

private def payUp (hasToken hasEquipment : Bool) : Option Bool := do
  let s := if hasToken then createTokens board opponent gold.id 1 else board
  let s ← if hasEquipment then (placeCard s opponent .weapon HVY_051).map Prod.fst else some s
  let (s, attack) ← placeInHand s payer HVY_208_R
  let defending ← runActions s ([act (.playCard attack)] ++ passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let hit ← runActions defending ([⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let resolving ← resolveSingleTrigger hit
  let finished ← if hasToken then runActions resolving [act (.pickMode 0)] else some resolving
  return linkHasKeyword defending link .overpower == (hasToken || hasEquipment) &&
    controlledPermanentCount finished payer gold.id == (if hasToken then 1 else 0) &&
    controlledPermanentCount finished opponent gold.id == 0 &&
    (finished.zone (.player opponent .weapon)).length == (if hasEquipment then 1 else 0) &&
    finished.lifeOf opponent == (if hasToken then 14 else 13)

#guard [HVY_059_Y, HVY_208_R].all CardDef.wfBool
#guard [true, false].all (fun accept => goldenSon accept == some true)
#guard goldenClash == some true
#guard payUp true false == some true
#guard payUp false true == some true
#guard payUp false false == some true

end FabTest.HeavyHittersGoldCards
