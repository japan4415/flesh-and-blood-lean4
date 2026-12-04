module

import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.AdversityEquipment

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef := {
  id := ⟨"Adversity Attack"⟩, front := {
    name := "Fixture Adversity Attack", types := [.action], subtypes := [.attack],
    cost := some { actionPoints := 1 }, power := some 4, defense := some 2 } }

private def blocks (gear token : CardDef) (slot : ZoneKind) (nameless : Bool := false) : Option Bool := do
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[gear, token, attack]⟩, active := some payer, turn := 4,
    phase := .startPhase, turnOrder := [payer, opponent] }
  let initial := (setup.setLife payer 30).setLife opponent 30
  let (s, armor) ← placeCard initial opponent slot gear
  let s := createTokens s payer token.id 1
  let [aura] := s.zone (.player payer .permanent) | none
  let mask : ContinuousEffect := {
    id := s.nextTimestamp, source := aura, controller := payer, target := .player payer
    op := .loseOwnedNames, duration := .thisTurn, timestamp := ⟨s.nextTimestamp⟩ }
  let masked := if nameless then { s with activeEffects := [mask], nextTimestamp := s.nextTimestamp + 1 } else s
  let frames := [.startPhaseWork payer, .actionPhaseStart payer]
  let (pending, _) ← (advance 64 { masked with pending := frames } []).toOption
  let [trigger] := pending.pendingTriggers | none
  let ready ← runActions pending [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩]
  let (ready, card) ← placeInHand ready payer attack
  let defending ← runActions ready (⟨.player payer, .playCard card⟩ :: passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let canBlock := ⟨.player opponent, .defendCard armor⟩
  let blocked := runActions defending [canBlock]
  let reaction := { defending with combat := defending.combat.map fun chain => { chain with step := .reaction } }
  return gear.wfBool && (ready.obj? aura).isNone &&
    !(canDefendWith { defending with destroyedCardsByPlayerThisTurn := [] } link opponent armor) &&
    (legalActions defending).contains canBlock == !nameless &&
    (equipmentDefensePlan? reaction armor).isSome == !nameless &&
    blocked.any (fun state => (state.combat.bind CombatChain.activeLink?).any (·.defending.contains armor)) == !nameless

#guard blocks HVY.HVY_199 TCC.TCC_107 .chest == some true
#guard blocks HVY.HVY_200 TCC.TCC_105 .arms == some true
#guard blocks HVY.HVY_201 HVY.HVY_240 .legs == some true
#guard blocks HVY.HVY_199 TCC.TCC_107 .chest true == some true

end FabTest.AdversityEquipment
