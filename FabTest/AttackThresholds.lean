module

import FabCards.HNT
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.AttackThresholds

open Fab FabCards FabTest.CruSimulationFixtures

private def prowess := HNT.HNT_073_B
private def enflame := PEN.PEN_250_R
private def tag := Supertype.talent .draconic

private def generic : CardDef := {
  id := ⟨"Attack thresholds fixture"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack],
    cost := some { actionPoints := 1 }, power := some 3 } }

private def board : GameState :=
  let base : GameState := {
    config := .ccDuel, cards := ⟨[prowess, enflame, generic]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0], nextTimestamp := 30 }
  ((base.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def previousLink (index : Nat) (controller : PlayerId) (draconic : Bool) : ChainLink := {
  linkId := ⟨index⟩, attacker := controller, defender := if controller == payer then opponent else payer
  attackLki := {
    cardId := none, name := "Earlier attack", owner := controller, controller,
    supertypes := if draconic then [tag] else [] } }

private def draconicThreshold (prior : Nat) : Option Bool := do
  let earlier := (List.range prior).map fun i => previousLink (i + 7) payer true
  let genericLink := previousLink 11 payer false
  let hostileLink := previousLink 12 opponent false
  let links := earlier ++ [genericLink, hostileLink]
  let (s, spell) ← placeInHand board payer enflame
  let ready := { s with combat := some { step := .resolution, links } }
  let attacking ← runActions ready (act (.playCard spell) :: passBoth)
  let resolved ← resolveSingleTrigger attacking
  let link ← resolved.combat.bind CombatChain.activeLink?
  let [continuousLink] := ((resolved.combat.map (·.links)).getD []).filter (·.linkId == genericLink.linkId) | none
  let withAttacks := resolved.linkHasSupertype continuousLink tag
  let noEffect := (resolved.expireEffects .thisCombatChain).linkHasSupertype continuousLink tag
  return enflame.wfBool && linkHasKeyword resolved link .goAgain == decide (prior ≥ 1) &&
    linkAttackPower resolved link == (if prior ≥ 3 then 4 else 2) &&
    withAttacks == decide (prior ≥ 2) && !noEffect && !(resolved.linkHasSupertype hostileLink tag) &&
    resolved.controlledChainLinkCount payer tag == prior + 1 + (if prior ≥ 2 then 1 else 0)

private def fourthAttack (previous : Nat) (accept : Bool) : Option Bool := do
  let (s, field) ← placeCard board payer .permanent prowess
  let (s, _) ← placeCard s payer .deck generic
  let (s, attack) ← placeInHand s payer generic
  let s := { s with attacksThisTurn := List.replicate previous payer ++ [opponent] }
  let attacking ← runActions s (act (.playCard attack) :: passBoth)
  if previous != 3 then return attacking.pendingTriggers.isEmpty else
  let offered ← resolveSingleTrigger attacking
  let resolved ← runActions offered [act (.pickMay accept)]
  return (resolved.zone (.player payer .permanent)).contains field == !accept &&
    (resolved.zone (.player payer .hand)).length == (if accept then 1 else 0)

private def upkeep (previous : Nat) : Option Bool := do
  let (s, field) ← placeCard board payer .permanent prowess
  let earlier := { s with attacksThisTurn := List.replicate previous payer ++ [opponent] }
  let (ending, _) ← (advance 64 (beginEndPhase earlier payer []) []).toOption
  let [trig] := ending.pendingTriggers | none
  let resolved ← runActions ending [act (.pickTriggerStart payer), act (.pickTrigger trig.id)]
  return (resolved.zone (.player payer .permanent)).contains field == decide (previous ≥ 3)

#guard [0, 1, 2, 3].all fun count => draconicThreshold count == some true
#guard prowess.wfBool
#guard fourthAttack 2 false == some true
#guard fourthAttack 3 true == some true
#guard fourthAttack 3 false == some true
#guard fourthAttack 4 false == some true
#guard upkeep 2 == some true
#guard upkeep 3 == some true

end FabTest.AttackThresholds
