module

import FabCards.ARD.AKO
import FabTest.CruSimulationFixtures
meta import FabCards.ARD.AKO
meta import FabTest.CruSimulationFixtures

/-!
# Tests: Strength Rules All banishes a cheap attack from the hit hero's arsenal
-/

namespace FabTest.StrengthRulesAllSimulations

open Fab FabTest.CruSimulationFixtures

private def strengthRulesAll := FabCards.ARD.AKO.AKO_013_R

private def cheapAttack : CardDef :=
  { id := ⟨"strength-cheap-attack"⟩
    front := { name := "Cheap attack", types := [.action], subtypes := [.attack],
               cost := some {}, power := some 3 } }

private def bigAttack : CardDef :=
  { id := ⟨"strength-big-attack"⟩
    front := { name := "Big attack", types := [.action], subtypes := [.attack],
               cost := some {}, power := some 10 } }

private def act (player : PlayerId) (kind : ActionKind) : Action := ⟨.player player, kind⟩

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[strengthRulesAll, cheapAttack, bigAttack]⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 9, actionPoints := 2 }

/-- Play Strength Rules All into a hit against an opponent holding one arsenal card. -/
private def hitInto (arsenalCard : CardDef) : Option Bool := do
  let (s, atk) ← placeInHand board payer strengthRulesAll
  let (s, _inArsenal) ← placeCard s opponent .arsenal arsenalCard
  let played ← runActions s [act payer (.playCard atk), act payer .pass, act opponent .pass,
    act payer .pass, act opponent .pass, act opponent .defendDone, act payer .pass, act opponent .pass,
    act payer .pass, act opponent .pass]
  let resolved ← resolveSingleTrigger played
  return (resolved.zone (.player opponent .arsenal)).isEmpty &&
    (resolved.zone (.player opponent .banished)).length == 1

#guard hitInto cheapAttack == some true
#guard hitInto bigAttack == some false

end FabTest.StrengthRulesAllSimulations
