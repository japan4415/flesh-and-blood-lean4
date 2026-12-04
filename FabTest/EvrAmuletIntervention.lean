module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrAmuletIntervention

open Fab FabCards FabTest.CruSimulationFixtures

private def amulet := EVR.EVR_180_B
private def setup : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[amulet]⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (s.setLife payer 3).setLife opponent 20

private def addSpell (s : GameState) (amount : Int) (declared : Bool) : Option GameState := do
  let (placed, id) ← addObject s .stack {
    kind := .layer ⟨0⟩ none 0 false, owner := opponent, controller := opponent, timestamp := ⟨s.nextTimestamp⟩ } .top
  let info : LayerInfo := {
    controller := opponent, heroTarget := if declared then some payer else none,
    triggerEffect := some (.prim (.dealDamage .arcane (.seated payer) (.const amount))) }
  return { placed with layerMeta := placed.layerMeta.insert id.n info }

private def action (source : ObjId) : Action := ⟨.player payer, .activateAbility source 0⟩

private def protectsAgainstLethalLayer : Option Bool := do
  let (s, item) ← placeCard setup payer .permanent amulet
  let threatened ← addSpell s 3 true
  let paid ← runActions threatened [action item]
  let resolved ← runActions paid (passBoth ++ passBoth)
  return amulet.wfBool && (legalActions threatened).contains (action item) &&
    (legalActions (threatened.setLife payer 4)).all (· != action item) &&
    paid.locate item == none && resolved.lifeOf payer == 1

private def whichDamageCounts : Option Bool := do
  let (s, item) ← placeCard setup payer .permanent amulet
  let unknown ← addSpell s 5 false
  let one ← addSpell s 2 true
  let two ← addSpell one 2 true
  let threatened ← addSpell two 3 true
  return [s, unknown, one, two].all (fun state => !(legalActions state).contains (action item)) &&
    (legalActions threatened).contains (action item)

private def combatDefenseCountsBeforePrevention : Option Bool := do
  let attack : CardDef := {
    id := ⟨"Amulet attack"⟩, front := {
      name := "Amulet attack", types := [.action], subtypes := [.attack], power := some 4 } }
  let block : CardDef := {
    id := ⟨"Amulet block"⟩, front := { name := "Amulet block", types := [.block], defense := some 2 } }
  let start := { setup with active := some opponent, cards := ⟨[amulet, attack, block]⟩ }
  let (s, item) ← placeCard start payer .permanent amulet
  let add (state : GameState) (owner : PlayerId) (card : CardDef) :=
    addObject state .combatChain {
      kind := .card ⟨state.nextId⟩ card.id, owner, controller := owner,
      timestamp := ⟨state.nextTimestamp⟩ } .top
  let (s, attackId) ← add s opponent attack
  let (s, blockId) ← add s payer block
  let link : ChainLink := {
    linkId := ⟨1⟩, attacker := opponent, defender := payer, attack := some attackId,
    attackLki := captureLki s attackId opponent }
  let threatened := { s with combat := some { step := .reaction, links := [link] } }
  let defended := { s with combat := some { step := .reaction, links := [link.addDefender blockId true false] } }
  return (legalActions threatened).contains (action item) &&
    !(legalActions defended).contains (action item)

#guard combatDefenseCountsBeforePrevention == some true

#guard protectsAgainstLethalLayer == some true
#guard whichDamageCounts == some true

end FabTest.EvrAmuletIntervention
