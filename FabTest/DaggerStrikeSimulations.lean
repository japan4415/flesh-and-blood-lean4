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

end FabTest.DaggerStrikeSimulations
