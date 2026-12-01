module

import FabCards.MON
import FabTest.CruSimulationFixtures
meta import FabCards.MON
meta import FabTest.CruSimulationFixtures

namespace FabTest.NativeAttackRecipientSimulations

open Fab FabTest.CruSimulationFixtures

private def attack : CardDef :=
  let plain := FabCards.WTR.WTR_203_R
  { plain with id := ⟨"recipient-fixture-attack"⟩, front := { plain.front with abilities := [
      .triggered .onHit false none none { body := .prim (.gainLife .controller (.const 1)) },
      .triggered .onHitHero false none none { body := .prim (.gainLife .controller (.const 2)) }] } }

private def living : CardDef :=
  { id := ⟨"recipient-fixture-ally"⟩
    front := { name := "Living recipient", types := [.action], subtypes := [.ally], life := some 8 } }

private def spectra : CardDef :=
  { id := ⟨"recipient-fixture-spectra"⟩
    front := { name := "Spectra recipient", types := [.action], subtypes := [.aura], keywords := [.spectra] } }

private def reaction := FabCards.WTR.WTR_215_R
private def sword := FabCards.WTR.WTR_115

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { resources := 6, actionPoints := 1 }

private def play (p : PlayerId) (id : ObjId) : Action := ⟨.player p, .playCard id⟩
private def hero : Action := ⟨.player payer, .pickHeroTarget opponent⟩
private def permanent (id : ObjId) : Action := ⟨.player payer, .pickObjectTarget id⟩

private def ordinary (aimAtHero : Bool) : Option Bool := do
  let (s, card) ← placeInHand (board [attack, living, reaction]) payer attack
  let (s, ally) ← placeCard s opponent .permanent living
  let (s, ours) ← placeCard s payer .permanent living
  let (s, hand) ← placeInHand s opponent reaction
  let targeting ← runActions s [play payer card]
  let available := legalActions targeting
  let visible := available.contains hero && available.contains (permanent ally) &&
    !(available.contains (permanent ours))
  let declared ← runActions targeting [(if aimAtHero then hero else permanent ally)]
  let entered ← runActions declared (passBoth ++ passBoth)
  let link ← entered.combat.bind CombatChain.activeLink?
  let defending : List Action := if aimAtHero then [⟨.player opponent, .defendDone⟩] ++ passBoth else []
  let reactions ← runActions entered defending
  let opponentPriority ← runActions reactions [⟨.player payer, .pass⟩]
  let (damaged, events) ← (step 64 opponentPriority ⟨.player opponent, .pass⟩).toOption
  let dmg := (attack.front.power.getD 0).toNat
  let hit ← damaged.combat.bind CombatChain.activeLink?
  let defenderCorrect := link.defender == opponent && link.targetsHero == aimAtHero
  let hitCorrect := hit.hit && hit.damageDealt == dmg
  let triggersCorrect := damaged.pendingTriggers.length == (if aimAtHero then 2 else 1)
  let eligibility := (legalActions opponentPriority).contains (play opponent hand) == aimAtHero
  let damageCorrect := if aimAtHero then damaged.lifeOf opponent == 24 - Int.ofNat dmg &&
      (livingPermanent? damaged ally).any (fun (_, life) => life == 8)
    else damaged.lifeOf opponent == 24 &&
      events.contains (.damageDealtToLivingCard ally .physical dmg) &&
      (livingPermanent? damaged ally).any (fun (_, life) => life == 8 - Int.ofNat dmg)
  return visible && defenderCorrect && hitCorrect && triggersCorrect && eligibility && damageCorrect

#guard ordinary true == some true
#guard ordinary false == some true

private def goneBeforeEntry : Option Bool := do
  let (s, card) ← placeInHand (board [attack, living]) payer attack
  let (s, ally) ← placeCard s opponent .permanent living
  let staged ← runActions s [play payer card, permanent ally]
  let removed := (destroyObjToGraveyard staged ally).1
  let resolved ← runActions removed passBoth
  return resolved.combat.isNone && resolved.lifeOf opponent == 24 &&
    (resolved.poolOf payer).actionPoints == 0 && (resolved.zone .stack).isEmpty &&
    (resolved.zone (.player payer .graveyard)).length == 1 && resolved.pendingTriggers.isEmpty

#guard goneBeforeEntry == some true

private def weaponSpectra (forced : Bool) : Option Bool := do
  let aura := if forced then FabCards.MON.MON_005_Y else spectra
  let (s, blade) ← placeCard (board [sword, aura]) payer .weapon sword
  let (s, target) ← placeCard s opponent .permanent aura
  let waiting ← runActions s [⟨.player payer, .attackWeapon blade⟩]
  let selected ← runActions waiting [permanent target]
  let [trigger] ← some selected.pendingTriggers | none
  let layered ← runActions selected [⟨.player payer, .pickTriggerStart opponent⟩,
    ⟨.player opponent, .pickTrigger trigger.id⟩]
  let destroyed ← runActions layered passBoth
  let cleared ← runActions destroyed passBoth
  return (legalActions waiting).contains hero == !forced &&
    trigger.controller == opponent && trigger.source == target &&
    (destroyed.obj? target).isNone && (cleared.zone (.player payer .weapon)).contains blade &&
    cleared.combat.isNone && cleared.lifeOf opponent == 24 && (cleared.zone .stack).isEmpty

#guard weaponSpectra false == some true
#guard weaponSpectra true == some true

private def invalidFirstAttackCloses : Option Bool := do
  let memorial : CardDef :=
    { id := ⟨"recipient-close-watch"⟩
      front := {
        name := "Fixture close observer", types := [.action], subtypes := [.aura],
        abilities := [.triggered .onChainClose false none none {
          body := .prim (.gainLife .controller (.const 1)) }] } }
  let (s, source) ← placeCard (board [sword, spectra, memorial]) payer .permanent memorial
  let (s, blade) ← placeCard s payer .weapon sword
  let (s, target) ← placeCard s opponent .permanent spectra
  let paid ← runActions s [⟨.player payer, .attackWeapon blade⟩, permanent target]
  let [spectraTrigger] := paid.pendingTriggers | none
  let layered ← runActions paid [⟨.player payer, .pickTriggerStart opponent⟩,
    ⟨.player opponent, .pickTrigger spectraTrigger.id⟩]
  let destroyed ← runActions layered passBoth
  let closing ← runActions destroyed passBoth
  let [closeTrigger] := closing.pendingTriggers | none
  let resolved ← runActions closing [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger closeTrigger.id⟩]
  return closing.combat.any (·.step == .close) && closeTrigger.source == source &&
    resolved.combat.isNone && resolved.lifeOf payer == 25 && resolved.lifeOf opponent == 24

#guard invalidFirstAttackCloses == some true

end FabTest.NativeAttackRecipientSimulations
