module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.EclecticMagnetism

open Fab FabCards FabTest.CruSimulationFixtures

private def magnetism := ROS.ROS_075_R

private def action : CardDef := {
  id := ⟨"Eclectic Magnetism fixture action"⟩
  front := {
    name := "Test Action", types := [.action], cost := some { actionPoints := 1 },
    keywords := [.goAgain] } }

private def instant : CardDef := {
  id := ⟨"Eclectic Magnetism fixture instant"⟩
  front := { name := "Test Instant", types := [.instant], cost := some {} } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def withPermission (accept : Bool) : Option (GameState × ObjId × ObjId × ObjId × ObjId) := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[magnetism, action, instant]⟩,
    turn := 4, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let start := ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 2, actionPoints := 1 }
  let (s, attack) ← placeInHand start payer magnetism
  let (s, anotherAttack) ← placeInHand s payer magnetism
  let (s, first) ← placeInHand s payer action
  let (s, second) ← placeInHand s payer action
  let (s, unrelated) ← placeInHand s payer instant
  let attacking ← runActions s (act (.playCard attack) :: passBoth)
  let prompt ← resolveSingleTrigger attacking
  let granted ← runActions prompt [act (.pickMay accept)]
  return (granted, first, second, unrelated, anotherAttack)

private def sameLink (accept : Bool) : Option Bool := do
  let (s, first, second, unrelated, anotherAttack) ← withPermission accept
  let ready ← runActions s (act (.playCard unrelated) :: passBoth)
  let permission := act (.playCard first true)
  let legal := (legalActions ready).contains permission
  if !accept then return !legal
  let used ← runActions ready [permission]
  let resolved ← runActions used passBoth
  let active := (resolved.combat.bind CombatChain.activeLink?).map (·.attack)
  return magnetism.wfBool && legal && !(legalActions ready).contains (act (.playCard first)) &&
    !(legalActions ready).contains (act (.playCard anotherAttack true)) &&
    (ready.poolOf payer).actionPoints == 0 && (used.poolOf payer).actionPoints == 0 &&
    (resolved.poolOf payer).actionPoints == 1 && !(legalActions resolved).contains (act (.playCard second true)) &&
    active.isSome && active == (ready.combat.bind CombatChain.activeLink?).map (·.attack)

private def chainClose : Option Bool := do
  let (s, first, _, _, _) ← withPermission true
  let closed := (closeCombatChainStep s).1
  return !(canPlayCard closed payer first true)

private def anotherLink : Option Bool := do
  let (s, first, _, _, anotherAttack) ← withPermission true
  let ended ← runActions s (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth ++ passBoth)
  let pool := (ended.poolOf payer).addActionPoints 1
  let next ← runActions (ended.setPool payer pool) (act (.playCard anotherAttack) :: passBoth)
  let prompt ← resolveSingleTrigger next
  let declined ← runActions prompt [act (.pickMay false)]
  return !(canPlayCard declined payer first true)

#guard sameLink true == some true
#guard sameLink false == some true
#guard chainClose == some true
#guard anotherLink == some true

end FabTest.EclecticMagnetism
