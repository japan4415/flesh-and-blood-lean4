module

import FabCards.OUT
import FabCards.HNT
import FabCards.MPA
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabCards.HNT
meta import FabCards.MPA
meta import FabTest.CruSimulationFixtures

namespace FabTest.AttackSubstitutionSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def defender : CardDef := {
  id := ⟨"swap-fixture-defender"⟩
  front := { name := "Fixture defender", types := [.action], defense := some 2 }
}

private def triggeredAttack : CardDef := WTR.draftCard {
  id := ⟨"swap-fixture-replacement"⟩
  front := {
    name := "Fixture replacement", types := [.action], subtypes := [.attack]
    color := some .blue, power := some 7, cost := some { actionPoints := 1, resources := 2 } }
} [
  .triggered .onAttack false none none { body := .prim (.gainLife .controller (.const 10)) },
  .triggered .onPlay false none none { body := .prim (.gainLife .controller (.const 10)) }
]

private def tooExpensive : CardDef := {
  triggeredAttack with
  id := ⟨"swap-fixture-expensive"⟩
  front := { triggeredAttack.front with cost := some { actionPoints := 1, resources := 3 } }
}

private def board (hero newAttack : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[hero, OUT.OUT_027_R, newAttack, defender]⟩,
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 5 }

private def activeLink (s : GameState) : Option ChainLink := s.combat.bind CombatChain.activeLink?

private def reaction (s : GameState) (attack block : ObjId) : Option GameState := do
  let defending ← runActions s (⟨.player payer, .playCard attack⟩ :: passBoth ++ passBoth)
  runActions defending ([⟨.player opponent, .defendCard block⟩, ⟨.player opponent, .defendDone⟩] ++ passBoth)

private def scenario (hero newAttack : CardDef) (eligible : Bool) (expectedPower : Nat) : Option Bool := do
  let (s, heroId) ← placeCard (board hero newAttack) payer .hero hero
  let (s, marker) ← placeCard s payer .deck defender
  let (s, attack) ← placeInHand s payer OUT.OUT_027_R
  let (s, replacement) ← placeInHand s payer newAttack
  let (s, block) ← placeInHand s opponent defender
  let ready ← reaction s attack block
  let before ← activeLink ready
  let old ← before.attack
  let [blocked] := before.defending | none
  let attackEffect : ContinuousEffect := {
    id := 80, source := old, controller := payer, target := .obj old,
    op := .addPower 20, duration := .thisChainLink, timestamp := ⟨80⟩ }
  let blockEffect : ContinuousEffect := {
    id := 81, source := blocked, controller := opponent, target := .attackDefenders old,
    op := .addDefense 2, duration := .thisChainLink, timestamp := ⟨81⟩ }
  let nextBlue : ContinuousEffect := {
    id := 82, source := heroId, controller := payer, target := .nextAttack { color := some .blue },
    op := .addPower 3, duration := .thisTurn, timestamp := ⟨82⟩ }
  let nextPlayedBlue : ContinuousEffect := {
    id := 83, source := heroId, controller := payer, target := .nextAttackCard { color := some .blue },
    op := .addPower 30, duration := .thisTurn, timestamp := ⟨83⟩ }
  let ready := { ready with activeEffects := [attackEffect, blockEffect, nextBlue, nextPlayedBlue] }
  let activate := Action.mk (.player payer) (.activateAbility heroId 0 (some old))
  let declaring ← runActions ready [activate]
  let canceled ← runActions declaring [⟨.player payer, .cancelPlay⟩]
  let (paid, costEvents) ← (step 64 declaring ⟨.player payer, .pickHandCostCard replacement⟩).toOption
  let [banished] := paid.zone (.player payer .banished) | none
  let passed ← runActions paid [⟨.player payer, .pass⟩]
  let (resolved, resultEvents) ← (step 64 passed ⟨.player opponent, .pass⟩).toOption
  let after ← activeLink resolved
  let newId ← after.attack
  let checks := (canceled.zone (.player payer .hand)).contains replacement &&
    (paid.obj? banished).any (·.faceDown) &&
    costEvents.contains (.banished payer banished true (some payer)) &&
    !(costEvents.any fun | .revealed .. => true | _ => false) &&
    resultEvents.contains (.revealed payer banished newAttack.id) &&
    after.linkId == before.linkId && after.defending == [blocked] &&
    after.attackRecipient == before.attackRecipient && after.attackReactionUsed &&
    resolved.activatedThisTurn.contains (heroId, 0) && resolved.lifeOf payer == 30 &&
    linkTotalDefense resolved after == 4 && resolved.activeEffects.any (·.id == 83)
  if eligible then
    let finished ← runActions resolved passBoth
    let deck := resolved.zone (.player payer .deck)
    return checks && newId != old && newId != banished && !(resolved.zone .combatChain).contains old &&
      (resolved.cardDefOf? newId).any (·.id == newAttack.id) &&
      deck.head? == some marker && (deck.getLast?.bind resolved.cardDefOf?).any (·.id == OUT.OUT_027_R.id) &&
      !after.playedFromHand && !after.playedFromArsenal && !after.playedFromBanished &&
      linkAttackPower resolved after == expectedPower &&
      finished.lifeOf opponent == 30 - (expectedPower - 4)
  else
    return checks && newId == old && !(paid.zone (.player payer .hand)).contains replacement &&
      (resolved.obj? banished).any (fun card => !card.faceDown) &&
      resolved.zone (.player payer .deck) == [marker] &&
      !(legalActions resolved).contains activate

#guard scenario OUT.OUT_001 triggeredAttack true 10 == some true
#guard scenario OUT.OUT_002 tooExpensive false 0 == some true
#guard scenario OUT.OUT_002 defender false 0 == some true
#guard scenario OUT.OUT_002 OUT.OUT_018_R true 7 == some true
#guard scenario OUT.OUT_002 OUT.OUT_019_Y true 6 == some true
#guard scenario OUT.OUT_002 OUT.OUT_020_B true 8 == some true
#guard scenario OUT.OUT_002 MPA.MPA_026_B true 9 == some true

private def stealthToken : Option Bool := do
  let hero := OUT.OUT_002
  let weapon := HNT.HNT_053
  let start := board hero triggeredAttack
  let start := { start with cards := ⟨[hero, weapon, triggeredAttack]⟩ }
  let (s, heroId) ← placeCard start payer .hero hero
  let (s, payment) ← placeInHand s payer triggeredAttack
  let equipped := createTokens s payer weapon.id 1 (zone := .weapon)
  let [dagger] := equipped.zone (.player payer .weapon) | none
  let stealth : ContinuousEffect := {
    id := 84, source := heroId, controller := payer, target := .obj dagger,
    op := .grantKeyword .stealth, duration := .thisTurn, timestamp := ⟨84⟩ }
  let armed := { equipped with activeEffects := [stealth] }
  let defending ← runActions armed (⟨.player payer, .attackWeapon dagger⟩ :: passBoth ++ passBoth)
  let reacting ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let before ← activeLink reacting
  let proxy ← before.attack
  let choose (target : ObjId) : Action := ⟨.player payer, .activateAbility heroId 0 (some target)⟩
  let (declared, events) ← (step 64 reacting (choose dagger)).toOption
  let layer ← (declared.zone .stack).head?
  let paid ← runActions declared [⟨.player payer, .pickHandCostCard payment⟩]
  let resolved ← runActions paid passBoth
  let after ← activeLink resolved
  let card ← after.attack.bind resolved.cardDefOf?
  return before.attackSource == some dagger && !(legalActions reacting).contains (choose proxy) &&
    events.contains (.targetedCombatCard layer dagger) && resolved.locate dagger == none &&
    resolved.locate proxy == none && (resolved.zone (.player payer .deck)).isEmpty &&
    card.id == triggeredAttack.id && after.attackSource.isNone && after.linkId == before.linkId

#guard stealthToken == some true

end FabTest.AttackSubstitutionSimulations
