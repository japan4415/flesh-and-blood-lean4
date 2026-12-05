module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.ConsumingBlasmophet

open Fab FabCards FabTest.CruSimulationFixtures

private def appetite := IAR.IAR_008_Y
private def command := IAR.IAR_036_B
private def blasmophet := IAR.Meta.IAR_221_meta

private def decoy : CardDef := {
  id := ⟨"Consuming other ally fixture"⟩
  front := { name := "Fixture Ally", types := [.token], subtypes := [.ally], power := some 2, life := some 2 } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (fromHand : Bool) : Option Bool := do
  let printed := if fromHand then appetite else command
  let s : GameState := {
    config := .ccDuel, cards := ⟨[appetite, command, blasmophet, decoy]⟩, active := some payer
    turn := 4, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 1, actionPoints := 1 }
  let s := createTokens (createTokens s opponent blasmophet.id 1) payer decoy.id 1
  let bystander ← (s.zone (.player payer .permanent)).head?
  let enemy ← (s.zone (.player opponent .permanent)).head?
  let (s, card) ← placeInHand s payer printed
  let enabling := if fromHand then .activateAbility card 0 else .playCard card
  let resolved ← runActions s (act enabling :: passBoth)
  let ready := createTokens resolved payer blasmophet.id 1
  let source ← (ready.zone (.player payer .permanent)).head?
  let activation := act (.activateAbility source 0)
  let attacked ← runActions ready (activation :: act (.pickHeroTarget opponent) :: passBoth ++ passBoth)
  let link ← attacked.combat.bind CombatChain.activeLink?
  let banished := (resolved.zone (.player payer .banished)).any fun id =>
    (resolved.cardDefOf? id).any (·.id == printed.id)
  return printed.wfBool && banished == fromHand &&
    (legalActions ready).contains activation &&
    !(legalActions ready).contains (act (.activateAbility bystander 0)) &&
    !(legalActions ready).contains (act (.activateAbility enemy 0)) &&
    !(legalActions (ready.expireEffects .thisTurn)).contains activation &&
    (attacked.obj? source).any (·.tapped) && link.attackSource == some source &&
    linkAttackPower attacked link == 6 && linkHasKeyword attacked link .goAgain

#guard scenario false == some true
#guard scenario true == some true

end FabTest.ConsumingBlasmophet
