module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.FortitudeOfAnvilheim

open Fab FabCards FabTest.CruSimulationFixtures

private def fortitude := OMN.OMN_242

private def hero : CardDef := {
  id := ⟨"Fortitude of Anvilheim fixture hero"⟩
  front := { name := "Fixture Hero", types := [.hero], life := some 30 } }

private def attack : CardDef := {
  id := ⟨"Fortitude of Anvilheim fixture action"⟩
  front := { name := "Fixture Attack", types := [.action], subtypes := [.attack], defense := some 3, power := some 5 } }

private def reaction : CardDef := {
  id := ⟨"Fortitude of Anvilheim fixture reaction"⟩
  front := { name := "Fixture Defense Reaction", types := [.defenseReaction], defense := some 3 } }

private def onChain (state : GameState) (owner : PlayerId) (card : CardDef) : Option (GameState × ObjId) :=
  addObject state .combatChain
    { kind := .card ⟨state.nextId⟩ card.id, owner, controller := owner, timestamp := ⟨state.nextTimestamp⟩ } .top

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario : Option Bool := do
  let base : GameState := {
    config := .ccDuel, cards := ⟨[fortitude, hero, attack, reaction]⟩, active := some payer,
    turn := 3, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((base.setLife payer 30).setLife opponent 30).setPool payer { resources := 2 }
  let (s, heroId) ← placeCard s payer .hero hero
  let (s, guard) ← placeCard s payer .weapon fortitude
  let (s, current) ← onChain s payer attack
  let (s, currentBlock) ← onChain s opponent attack
  let (s, oldBlock) ← onChain s opponent attack
  let (s, oldReaction) ← onChain s opponent reaction
  let older : ChainLink := {
    linkId := ⟨40⟩, attacker := payer, defender := opponent, defending := [oldBlock, oldReaction],
    attackLki := { cardId := none, name := "Earlier Weapon", owner := payer, controller := payer, types := [.weapon] } }
  let active : ChainLink := {
    linkId := ⟨41⟩, attacker := payer, defender := opponent, attack := some current, defending := [currentBlock],
    attackLki := captureLki s current payer }
  let ready := { s with combat := some { step := .reaction, links := [active, older] } }
  let selecting ← runActions ready (act (.activateAbility guard 0 none) :: passBoth)
  let .chooseModal _ _ _ _ choices _ :: _ := selecting.pending | none
  let settled ← runActions selecting [act (.pickMode 0)]
  let chain ← settled.combat
  let [untouched, updated] := chain.links | none
  let [returned] := settled.zone (.player opponent .hand) | none
  return fortitude.wfBool && choices.length == 1 && (settled.cardDefOf? returned).any (·.id == attack.id) &&
    (settled.obj? heroId).any (·.tapped) && (settled.poolOf payer).resources == 0 &&
    (settled.zone (.player payer .graveyard)).any (fun id => (settled.cardDefOf? id).any (·.id == fortitude.id)) &&
    untouched.defending == [currentBlock] && updated.defending == [oldReaction]

#guard scenario == some true

end FabTest.FortitudeOfAnvilheim
