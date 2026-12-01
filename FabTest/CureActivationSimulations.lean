module

import FabCards.MPA
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.CureActivationSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def strike : CardDef :=
  { id := ⟨"gloves-fixture-attack"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack]
      cost := some { actionPoints := 1 }, power := some 5 } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[MPA.AMO_005, OUT.OUT_234, OUT.OUT_235, strike]⟩
    active := some opponent, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority opponent 0] }
  ((s.setLife payer 35).setLife opponent 35).setPool opponent { actionPoints := 3 }

private def glove (infected : Bool) : Option Bool := do
  let (s, source) ← placeCard board payer .arms MPA.AMO_005
  let (s, id) ← placeInHand s opponent strike
  let localDisease := createTokens s payer OUT.OUT_235.id 1
  let s := if infected then createTokens localDisease opponent OUT.OUT_234.id 1 else localDisease
  let openStack ← runActions s [⟨.player opponent, .playCard id⟩,
    ⟨.player opponent, .pass⟩, ⟨.player payer, .pass⟩, ⟨.player opponent, .pass⟩]
  let link ← openStack.combat.bind CombatChain.activeLink?
  let attack ← link.attack
  let activate : Action := ⟨.player payer, .activateAbility source 0 (some attack)⟩
  if !infected then return !(legalActions openStack).contains activate
  let [disease] := openStack.zone (.player opponent .permanent) | none
  let staged ← runActions openStack [activate]
  let (paid, events) ← (step 64 staged ⟨.player payer, .pickObjectTarget disease⟩).toOption
  let resolved ← runActions paid passBoth
  let weakened ← resolved.combat.bind CombatChain.activeLink?
  let (endPhase, _) ← (advance 64 { resolved with pending := [.endPhaseStart opponent] } []).toOption
  let [trigger] := endPhase.pendingTriggers | none
  let ended ← runActions endPhase [⟨.player opponent, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩]
  return events.contains (.cured opponent disease) && (paid.locate disease).isNone &&
    controlledPermanentCount resolved payer OUT.OUT_235.id == 1 &&
    linkAttackPower resolved weakened == 4 && (resolved.locate source).isSome &&
    (ended.locate source).isNone

#guard glove true == some true
#guard glove false == some true

end FabTest.CureActivationSimulations
