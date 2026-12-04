module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.ScorpioCometTail

open Fab FabCards FabTest.CruSimulationFixtures

private def blade := OMN.OMN_049
private def lightning (hasLightning : Bool) : CardDef := {
  id := ⟨if hasLightning then "Scorpio Lightning" else "Scorpio Ordinary"⟩, front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack],
    supertypes := if hasLightning then [.talent .lightning] else [], power := some 2 } }
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scorpio (lightningAttack : Bool) : Option Bool := do
  let attack := lightning lightningAttack
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[blade, attack]⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((setup.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, weapon) ← placeCard s payer .weapon blade
  let (s, source) ← addObject s .combatChain {
    kind := .card ⟨s.nextId⟩ attack.id, owner := payer, controller := payer, timestamp := ⟨0⟩ }
  let past : ChainLink := {
    linkId := ⟨s.nextTimestamp⟩, attacker := payer, defender := opponent, attack := some source,
    attackLki := captureLki s source payer }
  let ready := { s with combat := some { step := .resolution, links := [past] } }
  let (removed, _) ← moveObj ready source (.player payer .graveyard)
  let use := act (.attackWeapon weapon)
  if !lightningAttack then return !(legalActions ready).contains use
  let paid ← runActions ready [use]
  let attacking ← runActions paid (passBoth ++ passBoth)
  let hit ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let finished ← resolveSingleTrigger hit
  return blade.wfBool && (legalActions ready).contains use && !(legalActions removed).contains use &&
    (paid.obj? weapon).any (·.tapped) && (paid.poolOf payer).actionPoints == 0 &&
    hit.lifeOf opponent == 29 && finished.lifeOf opponent == 28

#guard scorpio true == some true && scorpio false == some true

end FabTest.ScorpioCometTail
