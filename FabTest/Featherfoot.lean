module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.Featherfoot

open Fab FabCards FabTest.CruSimulationFixtures

private def talisman := EVR.EVR_190_Y

private def strike : CardDef := {
  id := ⟨"Featherfoot attack fixture"⟩
  front := {
    name := "Fixture Strike", types := [.action], subtypes := [.attack], power := some 3
    cost := some { actionPoints := 1 } } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[talisman, strike]⟩, active := some payer
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def test (gain : Int) (reaction ownerMatches : Bool) : Option Bool := do
  let owner := if ownerMatches then payer else opponent
  let (s, item) ← placeCard board owner .permanent talisman
  let (s, held) ← placeInHand s payer strike
  let defending ← runActions s (⟨.player payer, .playCard held⟩ :: passBoth ++ passBoth)
  let start ← if reaction then runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth) else some defending
  let link ← start.combat.bind CombatChain.activeLink?
  let attack ← link.attack
  let effect : Effect := .grant (.paidAttack attack) (.addPower (.const gain)) .thisChainLink
  let (ready, _) ← (advance 64 { start with
    pending := [.run payer attack false [] [effect], .priority payer 0] } []).toOption
  let expect := gain == 1 && reaction && ownerMatches
  let hasNewTrigger := ready.pendingTriggers.any (·.source == item)
  let resolved ← if expect then resolveSingleTrigger ready else some ready
  let after ← resolved.combat.bind CombatChain.activeLink?
  return talisman.wfBool && (linkAttackPower resolved after == (3 + gain).toNat) &&
    hasNewTrigger == expect && (resolved.locate item).isNone == expect &&
    linkHasKeyword resolved after .goAgain == expect

#guard test 1 true true == some true
#guard test 2 true true == some true
#guard test (-1) true true == some true
#guard test 1 false true == some true
#guard test 1 true false == some true

end FabTest.Featherfoot
