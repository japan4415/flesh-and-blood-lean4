module

import FabCards.MPA
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabTest.CruSimulationFixtures

namespace FabTest.OpponentChoiceSimulations

open Fab FabTest.CruSimulationFixtures

private def mortimer := FabCards.MPA.MPA_003
private def otherHero := FabCards.WTR.WTR_002
private def blind := FabCards.MPA.MPA_103_R
private def poison := FabCards.MPA.MPA_124_Y
private def frailty := FabCards.OUT.Meta.OUT_235_meta
private def inertia := FabCards.OUT.Meta.OUT_236_meta
private def bloodrot := FabCards.OUT.Meta.OUT_234_meta

private def duel : GameState :=
  let state : GameState :=
    { config := .ccDuel, cards := ⟨[mortimer, otherHero, blind, poison, frailty, inertia, bloodrot]⟩,
      phase := .actionPhase, active := some payer, turn := 4,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((state.setLife payer 24).setLife opponent 24).setPool payer { actionPoints := 2, resources := 5 }

private def diseaseCount (s : GameState) (p : PlayerId) : Nat :=
  [frailty, inertia, bloodrot].foldl (fun total card =>
    total + controlledPermanentCount s p card.id) 0

private def blindHit (mortimerInPlay : Bool) : Option Bool := do
  let hero := if mortimerInPlay then mortimer else otherHero
  let (started, _) ← placeCard duel payer .hero hero
  let (ready, id) ← placeInHand started payer blind
  let defending ← runActions ready (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  if !mortimerInPlay then return hit.pendingTriggers.isEmpty && diseaseCount hit opponent == 0
  let [trigger] := hit.pendingTriggers | none
  let choices ← runActions hit ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let wrong : Action := ⟨.player payer, .pickMode 1⟩
  let right : Action := ⟨.player opponent, .pickMode 1⟩
  let some (.chooseModal controller _ _ _ _ chooser) := choices.pending.head? | none
  let resolved ← runActions choices [right]
  return !(legalActions choices).contains wrong && controller == payer && chooser == some opponent &&
    controlledPermanentCount resolved opponent inertia.id == 1 &&
    diseaseCount resolved opponent == 1 && diseaseCount resolved payer == 0

#guard [true, false].all fun hasHero => blindHit hasHero == some true

private def poisonDuel : Option Bool := do
  let (ready, id) ← placeInHand duel payer poison
  let choosing ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let finished ← runActions choosing [⟨.player opponent, .pickMode 2⟩]
  return diseaseCount choosing opponent == 0 &&
    controlledPermanentCount finished opponent frailty.id == 1 &&
    controlledPermanentCount finished opponent inertia.id == 1 &&
    controlledPermanentCount finished opponent bloodrot.id == 0 &&
    diseaseCount finished payer == 0 && (finished.poolOf payer).actionPoints == 2

#guard poisonDuel == some true

private def poisonUpf : Option Bool := do
  let third : PlayerId := ⟨2⟩
  let initial :=
    { duel with
      config := { format := .upf, mode := .upf 3, ruleSet := .coreOnly }
      turnOrder := [payer, opponent, third] }
  let (placed, id) ← placeInHand (initial.setLife third 24) payer poison
  let choosing ← runActions placed [⟨.player payer, .playCard id⟩, ⟨.player payer, .pass⟩,
    ⟨.player opponent, .pass⟩, ⟨.player third, .pass⟩]
  let second ← runActions choosing [⟨.player opponent, .pickMode 0⟩]
  let finished ← runActions second [⟨.player third, .pickMode 1⟩]
  return diseaseCount second opponent == 0 && diseaseCount second third == 0 &&
    diseaseCount finished opponent == 2 && diseaseCount finished third == 2 &&
    controlledPermanentCount finished opponent frailty.id == 0 &&
    controlledPermanentCount finished third inertia.id == 0 &&
    diseaseCount finished payer == 0

#guard poisonUpf == some true

end FabTest.OpponentChoiceSimulations
