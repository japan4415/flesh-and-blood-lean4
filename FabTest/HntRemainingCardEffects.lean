module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.HntRemainingCardEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def act (kind : ActionKind) (player : PlayerId := payer) : Action := ⟨.player player, kind⟩

private def setup (cards : List CardDef) (turnPlayer : PlayerId := payer) : GameState :=
  let s : GameState := {
    config := .ccDuel
    cards := ⟨cards⟩
    active := some turnPlayer
    turn := 5
    phase := .actionPhase
    turnOrder := [payer, opponent]
    pending := [.priority turnPlayer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool turnPlayer { actionPoints := 2, resources := 4 }

private def fixture : CardDef := {
  id := ⟨"Hunted Test Card"⟩
  front := {
    name := "Hunted Test Card", types := [.action], color := some .blue,
    pitch := some 3, defense := some 3 } }

private def blade (talented : Bool) : CardDef := {
  id := ⟨"Hunted Test Dagger"⟩
  front := {
    name := "Hunted Test Dagger"
    types := [.weapon]
    subtypes := [.dagger, .oneHanded]
    supertypes := if talented then [.talent .draconic] else []
    power := some 2
    abilities := [WTR.weaponAttackAbility 0] } }

private def loyaltyBoard (count : Nat) : Option (GameState × ObjId × ObjId × ObjId) := do
  let loyalty := HNT.HNT_102_R
  let dagger := blade (count > 0)
  let (s, sword) ← placeCard (setup [loyalty, dagger]) payer .weapon dagger
  let (s, reaction) ← placeInHand s payer loyalty
  let attack ← runActions s (act (.attackWeapon sword) :: passBoth)
  let beforeDefense ← runActions attack passBoth
  let reacting ← runActions beforeDefense (act .defendDone opponent :: passBoth)
  let chain ← reacting.combat
  let link ← chain.activeLink?
  let attackId ← link.attack
  let previous := (List.range (count - 1)).map fun index =>
    { link with linkId := ⟨index + 2⟩, attack := none, attackSource := none }
  return ({ reacting with combat := some { chain with links := link :: previous } }, sword, reaction, attackId)

private def loyaltyModes (count : Nat) (legalModes : List Nat) : Option Bool := do
  let (state, _, reaction, _) ← loyaltyBoard count
  let announced ← runActions state [act (.playCard reaction)]
  let listed := (legalActions announced).filterMap fun action =>
    match action.kind with | .pickMode index => some index | _ => none
  return HNT.HNT_102_R.wfBool && listed == legalModes

private def allLoyaltyModes : Option Bool := do
  let (state, dagger, reaction, proxy) ← loyaltyBoard 3
  let enhanced ← runActions state ([act (.playCard reaction), act (.pickMode 7),
    act (.pickObjectTarget proxy), act (.pickObjectTarget dagger), act (.pickObjectTarget dagger)] ++ passBoth)
  let link ← enhanced.combat.bind CombatChain.activeLink?
  let struck ← runActions enhanced passBoth
  let marked ← resolveSingleTrigger struck
  return linkAttackPower enhanced link == 4 &&
    enhanced.activeEffects.any (fun effect => effect.allowsWeaponAttack payer dagger) &&
    marked.markedPlayers.contains opponent

private def themisConceals (count : Nat) : Option Bool := do
  let card := HNT.HNT_257_Y
  let (s, source) ← placeInHand (setup [card, fixture]) payer card
  let (s, soul) ← placeCard s payer .soul fixture
  let (s, target) ← placeCard s opponent .banished fixture
  let declared ← runActions s [act (.activateAbility source 0), act (.pickVariableResources (some count))]
  let selections := if count == 0 then [] else [
    act (.pickShuffleCard (some target)), act (.pickShuffleCard none),
    act (.pickShuffleCard (some soul)), act (.pickShuffleCard none)]
  let resolved ← runActions declared (selections ++ passBoth)
  return card.wfBool && resolved.locate source == none &&
    (resolved.zone (.player payer .soul)).length == (1 - count) &&
    (resolved.obj? target).any (·.faceDown) == (count == 1)

private def bellonaReturnsDamage : Option Bool := do
  let card := HNT.HNT_258_Y
  let weapon := blade false
  let (s, source) ← placeInHand (setup [card, weapon, fixture] opponent) payer card
  let (s, sword) ← placeCard s opponent .weapon weapon
  let (s, first) ← placeCard s payer .soul fixture
  let (s, second) ← placeCard s payer .soul fixture
  let armed ← runActions { s with pending := [.priority payer 0] }
    ([act (.activateAbility source 0 (some sword)), act (.pickVariableResources (some 2)),
      act (.pickShuffleCard (some first)), act (.pickShuffleCard (some second)), act (.pickShuffleCard none)] ++ passBoth)
  let shield : ReplacementEffect := {
    id := armed.nextTimestamp, source := sword, controller := opponent, stage := .prevention, action := .fixedPrevent 9 }
  let ready := { armed with
    pending := [.priority opponent 0]
    activeReplacements := [shield]
    nextTimestamp := armed.nextTimestamp + 1 }
  let attacking ← runActions ready (act (.attackWeapon sword) opponent :: passBoth.reverse)
  let damaged ← runActions attacking (passBoth.reverse ++ [act .defendDone] ++ passBoth.reverse ++ passBoth.reverse)
  let reflected ← resolveSingleTrigger damaged
  return card.wfBool && damaged.lifeOf payer == 18 && damaged.lifeOf opponent == 20 &&
    reflected.lifeOf opponent == 18 && (reflected.zone (.player payer .soul)).isEmpty

private def mentorReveals : Option Bool := do
  let mentor := HNT.ARK_007
  let attack : CardDef := {
    id := ⟨"Hunted Test Contract"⟩
    front := {
      name := "Hunted Test Contract", types := [.action], subtypes := [.attack],
      power := some 3, keywords := [.contract] } }
  let royal : CardDef := {
    id := ⟨"Hunted Test Royal"⟩
    front := {
      name := "Hunted Test Royal", types := [.hero], supertypes := [.talent .royal],
      life := some 20, intellect := some 4 } }
  let (s, arsenal) ← placeCard (setup [mentor, attack, royal]) payer .arsenal mentor
  let (s, _) ← placeCard s opponent .hero royal
  let (s, attackId) ← placeInHand s payer attack
  let hidden := updateSingleObject s arsenal fun card => { card with faceDown := true }
  let attacking ← runActions hidden (act (.playCard attackId) :: passBoth)
  let before ← runActions attacking (passBoth ++ [act .defendDone opponent] ++ passBoth)
  let unveiled ← runActions before (act (.activateAbility arsenal 0) :: passBoth)
  let active ← unveiled.combat.bind CombatChain.activeLink?
  return mentor.wfBool && (unveiled.obj? arsenal).any (!·.faceDown) &&
    !(legalActions unveiled).contains (act (.activateAbility arsenal 0)) &&
    linkHasKeyword unveiled active .goAgain && linkAttackPower unveiled active == 4

#guard loyaltyModes 0 [0] == some true
#guard loyaltyModes 1 [1, 2, 3] == some true
#guard loyaltyModes 2 [4, 5, 6] == some true
#guard loyaltyModes 4 [7] == some true
#guard allLoyaltyModes == some true
#guard themisConceals 0 == some true
#guard themisConceals 1 == some true
#guard bellonaReturnsDamage == some true
#guard mentorReveals == some true

private def mentorUpkeep (hasSilver : Bool) : Option Bool := do
  let mentor := HNT.ARK_007
  let silver : CardDef := {
    id := ⟨"Hunted Upkeep Silver"⟩
    front := { name := "Silver", types := [.token], subtypes := [.item] } }
  let hold := { fixture with id := ⟨"Hunted Upkeep Hold"⟩ }
  let (s, arsenal) ← placeCard (setup [mentor, silver, fixture, hold]) payer .arsenal mentor
  let (s, _) ← placeCard s payer .deck fixture
  let (s, _) ← placeCard s payer .pitch hold
  let s := if hasSilver then createTokens s payer silver.id 1 else s
  let (queued, _) ← (advance 64 { s with pending := [.endPhaseStart payer] } []).toOption
  let [upkeep] := queued.pendingTriggers | none
  let after ← runActions queued [act (.pickTriggerStart payer), act (.pickTrigger upkeep.id)]
  let inHand := (after.zone (.player payer .hand)).any (fun id => (after.cardDefOf? id).any (·.id == fixture.id))
  let bottom := (after.zone (.player payer .deck)).getLast?
  let mentorAtBottom := bottom.any fun id => (after.cardDefOf? id).any (·.id == mentor.id)
  return (after.locate arsenal == some (.player payer .arsenal)) == hasSilver &&
    (after.zone (.player payer .permanent)).isEmpty &&
    inHand == !hasSilver && mentorAtBottom == !hasSilver

#guard mentorUpkeep true == some true
#guard mentorUpkeep false == some true

end FabTest.HntRemainingCardEffects
