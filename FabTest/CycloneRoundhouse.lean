module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.CycloneRoundhouse

open Fab FabCards FabTest.CruSimulationFixtures

private def cyclone := OUT.OUT_050_Y
private def spinning := OUT.OUT_062_R

private def other : CardDef := {
  id := ⟨"Cyclone fixture action"⟩
  front := { name := "Different Attack", types := [.action], subtypes := [.attack], power := some 3, defense := some 2 } }

private def equipment : CardDef := {
  id := ⟨"Cyclone fixture armor"⟩
  front := { name := "Armor", types := [.equipment], subtypes := [.chest], defense := some 3 } }

private def reaction : CardDef := {
  id := ⟨"Cyclone fixture reaction"⟩
  front := { name := "Defense Reaction", types := [.defenseReaction], defense := some 4 } }

private def place (state : GameState) (owner : PlayerId) (card : CardDef) : Option (GameState × ObjId) :=
  addObject state .combatChain {
    kind := .card ⟨state.nextId⟩ card.id, owner, controller := owner, timestamp := ⟨0⟩ }

private def scenario (combo : Bool) : Option Bool := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[cyclone, spinning, other, equipment, reaction]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent] }
  let (s, priorAttack) ← place ((s.setLife payer 30).setLife opponent 28) payer (if combo then spinning else other)
  let (s, armor) ← place s opponent equipment
  let (s, ordinary) ← place s opponent other
  let (s, currentAttack) ← place s payer cyclone
  let (s, defendingInstant) ← place s opponent reaction
  let previous : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent, attack := some priorAttack
    attackLki := captureLki s priorAttack payer, hit := true, damageDealt := 2 }
  let previous := (previous.addDefender armor false false (some (.player opponent .chest))).addDefender ordinary true true
  let current : ChainLink := {
    linkId := ⟨2⟩, attacker := payer, defender := opponent, attack := some currentAttack
    attackLki := captureLki s currentAttack payer, defending := [defendingInstant] }
  let chain : CombatChain := { step := .defend, links := [current, previous] }
  let ready := { s with combat := some chain, pending := [.combatStep .reaction currentAttack] }
  let (triggered, _) ← (advance 64 ready []).toOption
  if !combo then
    return triggered.pendingTriggers.isEmpty && triggered.locate armor == some .combatChain &&
      triggered.locate defendingInstant == some .combatChain
  let choosing ← resolveSingleTrigger triggered
  let .chanceEffect _ _ _ _ outcomes :: _ := choosing.pending | none
  let choice ← outcomes.findIdx? (· ==
    .prim (.banishedCardEffect (.randomDefenderFromLink previous.linkId (some armor))))
  let after ← runActions choosing [⟨.chance, .pickMode choice⟩]
  let [active, prior] := (after.combat.map (·.links)).getD [] | none
  return cyclone.wfBool && outcomes.length == 2 && active.defending.isEmpty && prior.defending == [ordinary] &&
    prior.defendingEquipmentOrigins.isEmpty && linkDamageBeforePrevention after active == 5 &&
    prior.damageDealt == 2 && after.lifeOf opponent == 28 &&
    after.locate armor == none && after.locate defendingInstant == none &&
    (after.zone (.player opponent .banished)).length == 2

#guard scenario true == some true
#guard scenario false == some true

end FabTest.CycloneRoundhouse
