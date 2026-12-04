module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.DynYoji

open Fab FabCards FabTest.CruSimulationFixtures

private def third : PlayerId := ⟨2⟩

private def fighter : CardDef := {
  id := ⟨"Yoji Fixture Hero"⟩
  front := { name := "Yoji Fixture Hero", types := [.hero], intellect := some 4, life := some 20 } }

private def ward : CardDef := {
  id := ⟨"Yoji Fixture Ward"⟩
  front := { name := "Yoji Fixture Ward", types := [.action], subtypes := [.aura], keywords := [.ward 2] } }

private def passCycle : Nat → GameState → Option GameState
  | 0, game => some game
  | n + 1, game => do
    let .priority actor _ :: _ := game.pending | none
    let (next, _) ← (step 64 game ⟨.player actor, .pass⟩).toOption
    passCycle n next

private def scenario (blockable : Bool) : Option Bool := do
  let yoji := DYN.DYN_025
  let setup : GameState := {
    config := { format := .upf, mode := .upf 3 }, cards := ⟨[yoji, fighter, ward]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent, third],
    pending := [.priority opponent 0] }
  let setup := (((setup.setLife payer 20).setLife opponent 22).setLife third 20).setPool opponent { resources := 3 }
  let (game, protector) ← placeCard setup opponent .hero yoji
  let (game, victim) ← placeCard game third .hero fighter
  let (game, attacker) ← placeCard game payer .hero fighter
  let (game, aura) ← placeCard game opponent .permanent ward
  let activated ← runActions game [⟨.player opponent, .activateAbility protector 0 (some victim)⟩]
  let ready ← passCycle 3 activated
  let damage ← damagePreventionFrame? ready third .arcane 5 none (some (payer, attacker)) (preventable := blockable)
  let (sheltered, events) ← (advance 64 { ready with pending := [damage, .priority payer 0] } []).toOption
  let (later, _) ← (advance 64 { sheltered with pending := [
    .run payer attacker false [] [.prim (.dealDamage .arcane (.seated third) (.const 2))],
    .priority payer 0] } []).toOption
  return yoji.wfBool && (activationPlan? game opponent protector 0 (some protector)).isNone &&
    (activationPlan? ready opponent protector 0 (some victim)).isNone &&
    (ready.poolOf opponent).resources == 0 && sheltered.lifeOf third == 20 &&
    sheltered.lifeOf opponent == (if blockable then 20 else 17) &&
    events.contains (.damageDealt opponent .arcane (if blockable then 2 else 5)) &&
    sheltered.locate aura == none && sheltered.activeReplacements.isEmpty &&
    later.lifeOf third == 18 && later.lifeOf opponent == sheltered.lifeOf opponent

#guard scenario true == some true
#guard scenario false == some true

private def attack : CardDef := {
  id := ⟨"Yoji Test Attack"⟩
  front := {
    name := "Yoji Test Attack", types := [.action], subtypes := [.attack], power := some 5
    abilities := [.triggered .onHitHero false none none { body := .prim (.draw .controller (.const 1)) }] } }

private def combatScenario : Option Bool := do
  let yoji := DYN.DYN_025
  let setup : GameState := {
    config := { format := .upf, mode := .upf 3 }, cards := ⟨[yoji, fighter, attack]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent, third],
    pending := [.priority opponent 0] }
  let setup := (((setup.setLife payer 20).setLife opponent 22).setLife third 20).setPool opponent { resources := 3 }
  let (setup, protector) ← placeCard setup opponent .hero yoji
  let (setup, target) ← placeCard setup third .hero fighter
  let (setup, held) ← placeInHand setup payer attack
  let announced ← runActions setup [⟨.player opponent, .activateAbility protector 0 (some target)⟩]
  let ready ← passCycle 3 announced
  let (ready, source) ← moveObj ready held .combatChain
  let link : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := third, attackRecipient := some (.hero third)
    attack := some source, attackLki := captureLki ready source payer }
  let (damaged, events) ← (advance 64 { ready with
    combat := some { step := .reaction, links := [link] }
    pending := [.combatStep .damage source] } []).toOption
  let resolved ← damaged.combat.bind CombatChain.activeLink?
  return damaged.lifeOf third == 20 && damaged.lifeOf opponent == 18 &&
    events.contains (.damageDealt opponent .physical 4) && !resolved.hit &&
    resolved.damageDealt == 0 && damaged.pendingTriggers.isEmpty

#guard combatScenario == some true

end FabTest.DynYoji
