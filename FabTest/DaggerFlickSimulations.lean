module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.DaggerFlickSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef := {
  id := ⟨"flick-fixture-hero"⟩
  front := { name := "Fixture hero", types := [.hero], life := some 25 }
}

private def dagger : CardDef := {
  id := ⟨"flick-fixture-dagger"⟩
  front := {
    name := "Fixture dagger", types := [.weapon], subtypes := [.dagger, .oneHanded], power := some 1,
    abilities := [.triggered .onHitHero false none none { body := .prim (.gainLife .controller (.const 1)) }] }
}

private def attack : CardDef := {
  id := ⟨"flick-fixture-attack"⟩
  front := { name := "Fixture attack", types := [.action], subtypes := [.attack], power := some 3 }
}

private def table : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[hero, dagger, attack, OUT.OUT_139]⟩, active := some payer, turn := 5,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (s.setLife payer 25).setLife opponent 25

private def orderTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def scenario (earlier : Bool) (shields : Nat) : Option Bool := do
  let (s, selfHero) ← placeCard table payer .hero hero
  let (s, theirHero) ← placeCard s opponent .hero hero
  let (s, knives) ← placeCard s payer .arms OUT.OUT_139
  let (s, arm) ← placeCard s payer .weapon dagger
  let (s, weapon) ← if earlier then moveObj s arm .combatChain else some (s, arm)
  let (s, original) ← placeInHand s payer attack
  let (s, attacking) ← moveObj s original .combatChain
  let current : ChainLink := {
    linkId := ⟨2⟩, attacker := payer, defender := opponent, attack := some attacking,
    attackLki := captureLki s attacking payer }
  let previous : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent, attackSource := some weapon,
    attackLki := captureLki s weapon payer }
  let fixed (id : Nat) : ReplacementEffect := {
    id, source := theirHero, controller := opponent, stage := .prevention, action := .fixedPrevent 1 }
  let ready := { s with
    combat := some { step := .reaction, links := [current] ++ (if earlier then [previous] else []) }
    activeReplacements := (List.range shields).map (fun n => fixed (80 + n))
    pending := [.priority payer 0, .combatStep .damage attacking] }
  let select (target : ObjId) : Action :=
    ⟨.player payer, .activateAbility knives 0 (some weapon) (some target)⟩
  let alreadyAttacking := { ready with
    combat := ready.combat.map fun chain =>
      chain.updateActiveLink fun link => { link with attackSource := some weapon } }
  let (paid, declaration) ← (step 64 ready (select theirHero)).toOption
  let layer ← (paid.zone .stack).head?
  let passed ← runActions paid [⟨.player payer, .pass⟩]
  let (offered, outcome) ← (step 64 passed ⟨.player opponent, .pass⟩).toOption
  let (resolved, later) ← if 1 < shields then
    (step 64 offered ⟨.player opponent, .pickReplacement (some 80)⟩).toOption
    else some (offered, [])
  let events := outcome ++ later
  let link ← resolved.combat.bind CombatChain.activeLink?
  let hit := shields == 0
  let finished ← if hit then orderTrigger resolved else some resolved
  return (legalActions ready).contains (select selfHero) && !(legalActions alreadyAttacking).contains (select theirHero) &&
    declaration.contains (.targetedWeapon layer weapon) && declaration.contains (.targetedHero layer opponent) &&
    events.contains (.destroyed weapon) && resolved.locate weapon == none &&
    resolved.activatedThisTurn.contains (knives, 0) &&
    events.contains (.flickedDaggerHit payer opponent weapon) == hit &&
    events.contains (.heroHitOnLink payer opponent attacking) == hit &&
    link.didHit == hit && !link.hit && link.attack == some attacking &&
    (resolved.weaponHitsThisTurn.count weapon) == (if hit then 1 else 0) &&
    resolved.lifeOf opponent == (if hit then 24 else 25) && finished.lifeOf payer == (if hit then 26 else 25)

#guard scenario false 0 == some true
#guard scenario true 0 == some true
#guard scenario false 1 == some true
#guard scenario false 2 == some true

end FabTest.DaggerFlickSimulations
