module

import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.MpgGuardianHeroSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def bravo (crush : Bool) : Option Bool := do
  let hero := MPG.BDD_001
  let card : CardDef := {
    id := ⟨"Bravo Test Attack"⟩
    front := {
      name := "Bravo Test Attack"
      types := [.action]
      subtypes := [.attack]
      power := some 4
      keywords := if crush then [.crush] else [] } }
  let before : GameState := {
    config := .ccDuel
    cards := ⟨[hero, card]⟩
    active := some payer
    turn := 4
    phase := .actionPhase
    turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  let before := ((before.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 2 }
  let (s, bravoId) ← placeCard before payer .hero hero
  let (s, arsenal) ← placeCard s payer .arsenal card
  let s := updateSingleObject s arsenal (fun object => { object with faceDown := true })
  let exposed ← runActions s (⟨.player payer, .activateAbility bravoId 0⟩ :: passBoth)
  let attacking ← runActions exposed (⟨.player payer, .playCard arsenal⟩ :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return hero.wfBool && (exposed.obj? bravoId).any (·.tapped) && (exposed.obj? arsenal).any (!·.faceDown) &&
    (exposed.poolOf payer).resources == 0 && (exposed.poolOf payer).actionPoints == 1 &&
    linkAttackPower attacking link == (if crush then 6 else 4) &&
    (linkHasKeyword attacking link .dominate == crush)

#guard bravo true == some true
#guard bravo false == some true

private def mountain (join : Bool) : Option Bool := do
  let base := MPG.MPG_113
  let attack : CardDef := {
    id := ⟨"Mountain Test Attack"⟩
    front := {
      name := "Mountain Test Attack", types := [.action], subtypes := [.attack],
      power := some 5, defense := some 3, cost := some { actionPoints := 1 } } }
  let instant : CardDef := {
    id := ⟨"Mountain Test Instant"⟩
    front := { name := "Mountain Test Instant", types := [.instant], defense := some 3 } }
  let s : GameState := {
    config := .ccDuel, cards := ⟨[base, attack, instant]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }
  let (s, strike) ← placeInHand s payer attack
  let (s, legs) ← placeCard s opponent .legs base
  let (s, block) ← placeInHand s opponent attack
  let (s, extra) ← placeInHand s opponent attack
  let (s, wrong) ← placeInHand s opponent instant
  let defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩
  let attacking ← runActions s (⟨.player payer, .playCard strike⟩ :: passBoth)
  let picking ← runActions attacking passBoth
  let defended ← runActions picking [defend (.defendCard legs), defend (.defendCard block), defend .defendDone]
  let choosing ← resolveSingleTrigger defended
  let offers := legalActions choosing
  let selected ← if join then runActions choosing [defend (.pickShuffleCard (some extra))] else some choosing
  let resolved ← runActions selected [defend (.pickShuffleCard none)]
  let link ← resolved.combat.bind CombatChain.activeLink?
  return base.wfBool && offers.contains (defend (.pickShuffleCard (some extra))) &&
    !(offers.contains (defend (.pickShuffleCard (some wrong)))) &&
    link.defending.length == (if join then 3 else 2) &&
    linkTotalDefense resolved link == (if join then 8 else 4)

#guard mountain false == some true
#guard mountain true == some true

end FabTest.MpgGuardianHeroSimulations
