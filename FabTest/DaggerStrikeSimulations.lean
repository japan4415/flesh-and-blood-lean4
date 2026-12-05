module

import FabCards.HNT
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.DaggerStrikeSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def dagger := WTR.WTR_078
private def kiss := HNT.HNT_012_R
private def knives := OUT.OUT_139

private def hero (draconic : Bool) : CardDef :=
  { id := ⟨"test-dagger-strike-hero"⟩
    front := {
      name := "Test hero", types := [.hero], life := some 40, intellect := some 4
      supertypes := if draconic then [.talent .draconic] else [.generic] } }

private def starter : CardDef :=
  { id := ⟨"test-draconic-starter"⟩
    front := {
      name := "Test Draconic starter", types := [.action], subtypes := [.attack]
      supertypes := [.talent .draconic], power := some 1
      cost := some { actionPoints := 1 }, keywords := [.goAgain] } }

private def fixture (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[dagger, kiss, knives, starter] ++ cards⟩,
    active := some payer, turn := 7, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 40).setPool payer { actionPoints := 5, resources := 15 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def startAttack (state : GameState) (card : CardDef) : Option GameState := do
  let (ready, id) ← placeInHand state payer card
  runActions ready (act (.playCard id) :: passBoth)

private def resolveHit (state : GameState) : Option GameState :=
  runActions state (passBoth ++ [defend .defendDone] ++ passBoth ++ passBoth)

private def firstDraconicLink (state : GameState) : Option GameState := do
  let started ← startAttack state starter
  let hit ← resolveHit started
  runActions hit passBoth

private def declareDagger (state : GameState) (target : ObjId) : Option GameState := do
  let [trigger] := state.pendingTriggers | none
  runActions state [act (.pickTriggerStart payer), act (.pickTrigger trigger.id none (some target))]

private def strike (card : CardDef) (qualifies draconic accept : Bool) : Option Bool := do
  let (s, daggerId) ← placeCard (fixture [card, hero draconic]) payer .weapon dagger
  let (s, opponentDagger) ← placeCard s opponent .weapon dagger
  let (s, _) ← placeCard s opponent .hero (hero draconic)
  let attacked ← startAttack s card
  if !qualifies then
    return attacked.pendingTriggers.isEmpty && attacked.locate daggerId == some (.player payer .weapon)
  let [trigger] := attacked.pendingTriggers | none
  let stacked ← declareDagger attacked daggerId
  let choosing ← runActions stacked passBoth
  let (done, events) ← (step 64 choosing (act (.pickMay accept))).toOption
  return trigger.targetChoices attacked == [(none, some daggerId)] &&
    (done.locate daggerId).isNone && done.locate opponentDagger == some (.player opponent .weapon) &&
    done.lifeOf opponent == (if accept then 39 else 40) &&
    events.contains (.flickedDaggerHit payer opponent daggerId) == accept &&
    events.contains (.destroyed daggerId)

#guard [HNT.HNT_017_R, HNT.HNT_018_Y, HNT.HNT_019_B, HNT.HNT_188_R, HNT.HNT_189_Y, HNT.HNT_190_B].all
  fun card => [false, true].all fun accept => strike card true false accept == some true

#guard [HNT.HNT_080_R, HNT.HNT_081_Y, HNT.HNT_082_B].all fun card =>
  [false, true].all fun draconic => strike card draconic draconic true == some true

private def withoutDagger : Option Bool := do
  let card := HNT.HNT_017_R
  let attacked ← startAttack (fixture [card]) card
  let done ← runActions attacked passBoth
  return done.pendingTriggers.isEmpty && (legalActions done).contains (defend .defendDone)

#guard withoutDagger == some true

private def daggerAttackCard (useKnives : Bool) : Option Bool := do
  let card := HNT.HNT_017_R
  let (s, arm) ← placeCard (fixture [card, hero false]) payer .arms knives
  let (s, priorDagger) ← addObject s .combatChain
    { kind := .card ⟨s.nextId⟩ kiss.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let (s, heroId) ← placeCard s opponent .hero (hero false)
  let firstLink : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent, attack := some priorDagger
    attackLki := captureLki s priorDagger payer }
  let s := { s with combat := some { step := .resolution, links := [firstLink] } }
  let started ← if useKnives then do
      let playing ← startAttack s starter
      runActions playing (passBoth ++ [defend .defendDone] ++ passBoth)
    else startAttack s card
  let resolved ← if useKnives then
      runActions started (act (.activateAbility arm 0 (some priorDagger) (some heroId)) :: passBoth)
    else do
      let stacked ← declareDagger started priorDagger
      runActions stacked (passBoth ++ [act (.pickMay true)])
  let finished ← resolveSingleTrigger resolved
  return (resolved.locate priorDagger).isNone && resolved.lifeOf opponent == 39 &&
    finished.lifeOf opponent == 38 &&
    (finished.zone (.player payer .graveyard)).any (fun id => (finished.cardDefOf? id).any (·.id == kiss.id))

#guard [false, true].all fun knives => daggerAttackCard knives == some true

private def dance (hasFirstLink : Bool) : Option Bool := do
  let card := HNT.HNT_064_R
  let (s, blade) ← placeCard (fixture [card]) payer .weapon dagger
  let ready ← if hasFirstLink then firstDraconicLink s else some s
  let attacking ← startAttack ready card
  let link ← attacking.combat.bind CombatChain.activeLink?
  let result ← resolveHit attacking
  if !hasFirstLink then
    return result.pendingTriggers.isEmpty && !linkHasKeyword attacking link .goAgain
  let stacked ← declareDagger result blade
  let burned ← runActions stacked (passBoth ++ [act (.pickMay true)])
  return (burned.locate blade).isNone && burned.lifeOf opponent == result.lifeOf opponent - 1 &&
    linkHasKeyword attacking link .goAgain

#guard [false, true].all fun first => dance first == some true

private def stance (card : CardDef) (grantsAgain playsCard : Bool) : Option Bool := do
  let (s, aura) ← placeCard (fixture [card]) payer .permanent card
  let starting := { s with phase := .startPhase, pending := [.startPhaseWork payer, .actionPhaseStart payer] }
  let (queued, _) ← (advance 64 starting []).toOption
  let [trigger] := queued.pendingTriggers | none
  let ready ← runActions queued [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let attack ← if playsCard then startAttack ready kiss else do
    let (armed, weapon) ← placeCard ready payer .weapon dagger
    runActions armed (act (.attackWeapon weapon) :: passBoth)
  let link ← attack.combat.bind CombatChain.activeLink?
  return (ready.locate aura).isNone && linkHasKeyword attack link .goAgain == grantsAgain &&
    linkAttackPower attack link == (if playsCard then 3 else 1) + (if grantsAgain then 0 else 1)

#guard [false, true].all fun attackCard =>
  stance HNT.HNT_125_Y true attackCard == some true && stance HNT.HNT_127_B false attackCard == some true

private def wrath : Option Bool := do
  let card := HNT.HNT_061_R
  let (s, weapon) ← placeCard (fixture [card]) payer .weapon dagger
  let linked ← firstDraconicLink s
  let attacked ← startAttack linked card
  let ready ← resolveSingleTrigger attacked
  let cost := (card.front.cost.map (·.resources)).getD 0
  let (closed, _) := closeCombatChainStep ready
  return objEffectivePower ready weapon == some 2 &&
    nextWeaponAttackResourceCost ready payer weapon 2 == 1 &&
    nextWeaponAttackResourceCost closed payer weapon 2 == 2 &&
    (ready.poolOf payer).resources == 15 - (cost - 1)

#guard wrath == some true

private def stab (card : CardDef) (bonus : Nat) (marked accept : Bool) : Option Bool := do
  let start := fixture [card]
  let s := if marked then markPlayer start opponent else start
  let (s, blade) ← placeCard s payer .weapon dagger
  let (s, reaction) ← placeInHand s payer card
  let ready ← runActions s (act (.attackWeapon blade) ::
    (passBoth ++ passBoth ++ [defend .defendDone] ++ passBoth))
  let boosted ← runActions ready (act (.playCard reaction) :: passBoth)
  let link ← boosted.combat.bind CombatChain.activeLink?
  let hit ← runActions boosted passBoth
  let rewarded ← if marked then do
      let offered ← resolveSingleTrigger hit
      runActions offered [act (.pickMay accept)]
    else some hit
  let done ← runActions rewarded passBoth
  return linkAttackPower boosted link == 1 + bonus &&
    done.pendingTriggers.isEmpty && !isPlayerMarked done opponent &&
    canAttackWithWeapon done payer blade == (marked && accept)

#guard [(HNT.HNT_211_R, 3), (HNT.HNT_212_Y, 2), (HNT.HNT_213_B, 1)].all fun (card, bonus) =>
  [false, true].all fun marked => [false, true].all fun accept => stab card bonus marked accept == some true

private def perforate (targetAttackAction : Bool) : Option Bool := do
  let card := HNT.HNT_197_Y
  let sword := WTR.WTR_040
  let blade : CardDef := { dagger with
    id := ⟨"Fixture two-resource dagger"⟩
    front := { dagger.front with abilities := [WTR.weaponAttackAbility 2] } }
  let daggerAttack : CardDef := { starter with
    id := ⟨"Fixture Dagger attack action"⟩
    front := { starter.front with subtypes := [.attack, .dagger] } }
  let (s, first) ← placeCard (fixture [card, sword, blade, daggerAttack]) payer .weapon blade
  let (s, second) ← placeCard s payer .weapon blade
  let (s, other) ← placeCard s payer .weapon sword
  let (s, _) ← placeCard s payer .deck starter
  let (s, id) ← placeInHand s payer card
  let attacking ← startAttack s daggerAttack
  let ready ← runActions attacking (passBoth ++ [defend .defendDone] ++ passBoth)
  let daggerCard ← ready.combat.bind CombatChain.activeLink? >>= (·.attack)
  let choosing ← runActions ready [act (.playCard id)]
  let choices := legalActions choosing
  let selected := if targetAttackAction then daggerCard else first
  let done ← runActions choosing (act (.pickObjectTarget selected) :: passBoth)
  let offered := choices.contains (act (.pickObjectTarget first)) &&
    choices.contains (act (.pickObjectTarget second)) && !choices.contains (act (.pickObjectTarget other)) &&
    choices.contains (act (.pickObjectTarget daggerCard))
  let drew := (done.zone (.player payer .hand)).any (fun id => (done.cardDefOf? id).any (·.id == starter.id))
  if targetAttackAction then return offered && drew && nextWeaponAttackResourceCost done payer first 2 == 2
  let prior ← runActions done (passBoth ++ passBoth)
  let attack := act (.attackWeapon first)
  let firstAttack ← runActions prior (attack :: passBoth)
  let firstHit ← resolveHit firstAttack
  let secondChance ← runActions firstHit passBoth
  let secondAttack ← runActions secondChance (attack :: passBoth)
  let secondHit ← resolveHit secondAttack
  let spent ← runActions secondHit passBoth
  return offered && drew &&
    nextWeaponAttackResourceCost done payer first 2 == 1 &&
    nextWeaponAttackResourceCost done payer second 2 == 2 &&
    (prior.poolOf payer).resources - (firstAttack.poolOf payer).resources == 1 &&
    (secondChance.poolOf payer).resources - (secondAttack.poolOf payer).resources == 1 &&
    canAttackWithWeapon secondChance payer first && !canAttackWithWeapon spent payer first

#guard [false, true].all fun targeting => perforate targeting == some true

private def flurryStance : Option Bool := do
  let card := HNT.HNT_126_R
  let sword := WTR.WTR_040
  let (s, aura) ← placeCard (fixture [card, sword]) payer .permanent card
  let (s, first) ← placeCard s payer .weapon dagger
  let (s, second) ← placeCard s payer .weapon dagger
  let (s, other) ← placeCard s payer .weapon sword
  let (s, opposing) ← placeCard s opponent .weapon dagger
  let starting := { s with phase := .startPhase, pending := [.startPhaseWork payer, .actionPhaseStart payer] }
  let (queued, _) ← (advance 64 starting []).toOption
  let [trigger] := queued.pendingTriggers | none
  let done ← runActions queued [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  return (done.locate aura).isNone &&
    weaponAttackLimit done done.activeEffects payer first == 2 &&
    weaponAttackLimit done done.activeEffects payer second == 2 &&
    weaponAttackLimit done done.activeEffects payer other == 1 &&
    weaponAttackLimit done done.activeEffects opponent opposing == 1

#guard flurryStance == some true

private def fireAndBrimstone : Option Bool := do
  let card := HNT.HNT_105_R
  let sword := WTR.WTR_040
  let (s, blade) ← placeCard (fixture [card, sword]) payer .weapon dagger
  let (s, other) ← placeCard s payer .weapon sword
  let (s, opposing) ← placeCard s opponent .weapon dagger
  let (s, id) ← placeInHand s payer card
  let linked ← firstDraconicLink s
  let ready ← runActions linked (act (.attackWeapon blade) ::
    (passBoth ++ passBoth ++ [defend .defendDone] ++ passBoth))
  let boosted ← runActions ready (act (.playCard id) :: passBoth)
  let link ← boosted.combat.bind CombatChain.activeLink?
  return linkAttackPower boosted link == 2 && objEffectivePower boosted blade == some 2 &&
    objEffectivePower boosted opposing == some 1 &&
    weaponAttackLimit boosted boosted.activeEffects payer blade == 2 &&
    weaponAttackLimit boosted boosted.activeEffects payer other == 1 &&
    (ready.poolOf payer).resources - (boosted.poolOf payer).resources == 1

#guard fireAndBrimstone == some true

private def exposed (marked : Bool) : Option Bool := do
  let card := HNT.HNT_237_B
  let (s, id) ← placeInHand (fixture [card]) payer card
  let s := if marked then markPlayer s payer else s
  let attacked ← startAttack s starter
  let ready ← runActions attacked (passBoth ++ [defend .defendDone] ++ passBoth)
  let play := act (.playCard id)
  if marked then return !(legalActions ready).contains play
  let done ← runActions ready (play :: passBoth)
  let link ← done.combat.bind CombatChain.activeLink?
  return linkAttackPower done link == 2 && isPlayerMarked done opponent

#guard [false, true].all fun marked => exposed marked == some true

end FabTest.DaggerStrikeSimulations
