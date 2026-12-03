module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.StarStruck

open Fab FabCards FabTest.CruSimulationFixtures

private def attack (power : Option Int) : CardDef := {
  id := ⟨"Star Struck fixture attack " ++ toString power⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack]
    cost := some { actionPoints := 1 }, power } }

private def block (defense : Int) : CardDef := {
  id := ⟨"Star Struck fixture block " ++ toString defense⟩
  front := { name := "Fixture Block", types := [.action], defense := some defense } }

private def ally (power : Int) : CardDef := {
  id := ⟨"Star Struck fixture ally " ++ toString power⟩
  front := {
    name := "Fixture Ally", types := [.action], subtypes := [.ally], power := some power
    life := some 3, abilities := [
      .activated .action false { actionPoints := 1 } [] none false { body := .prim (.arenaAttack .ally) }] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def scenario (crushed : Bool) : Option Bool := do
  let card := DTD.DTD_203_Y
  let s : GameState := {
    config := .ccDuel,
    cards := ⟨[card, WTR.WTR_038, WTR.WTR_040, attack (some 4), attack (some 5), attack none,
      block 6, block 7, ally 4, ally 5]⟩,
    active := some payer, turn := 3, turnOrder := [payer, opponent], phase := .actionPhase,
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 7 }
  let (s, _) ← placeCard s payer .hero WTR.WTR_038
  let (s, weapon) ← placeCard s opponent .weapon WTR.WTR_040
  let (s, weakAlly) ← placeCard s opponent .permanent (ally 4)
  let (s, strongAlly) ← placeCard s opponent .permanent (ally 5)
  let (s, noPower) ← placeInHand s opponent (attack none)
  let (s, equalPower) ← placeInHand s opponent (attack (some 4))
  let (s, higherPower) ← placeInHand s opponent (attack (some 5))
  let (s, shielding) ← placeInHand s opponent (block (if crushed then 6 else 7))
  let (s, strike) ← placeInHand s payer card
  let attacking ← runActions s ([act (.playCard strike), act (AttackTarget.hero opponent).selection] ++ passBoth ++ passBoth)
  let hit ← runActions attacking ([defend (.defendCard shielding), defend .defendDone] ++ passBoth ++ passBoth)
  let restricted ← if crushed then resolveSingleTrigger hit else some hit
  let closed := (closeCombatChainStep restricted).1
  let nextStart := ({ closed with active := some opponent, turn := 4, phase := .startPhase }).startTurnEffects
  let next := ({ nextStart with phase := .actionPhase, pending := [.priority opponent 0] }).setPool
    opponent { actionPoints := 1, resources := 7 }
  let expired := next.finishTurnEffects
  let nextLegal := legalActions next
  let test (kind : ActionKind) (restrictedByCrush : Bool) :=
    (nextLegal.contains (defend kind)) == (!crushed || !restrictedByCrush)
  return card.wfBool && hit.lifeOf opponent == (if crushed then 26 else 27) &&
    hit.pendingTriggers.length == (if crushed then 1 else 0) &&
    !closed.prohibitsAttacksAtPower opponent (some 4) &&
    test (.playCard noPower) true && test (.playCard equalPower) true && test (.playCard higherPower) false &&
    test (.attackWeapon weapon) true && test (.activateAbility weakAlly 0) true &&
    test (.activateAbility strongAlly 0) false &&
    (legalActions expired).contains (defend (.playCard equalPower))

#guard scenario true == some true
#guard scenario false == some true

end FabTest.StarStruck
