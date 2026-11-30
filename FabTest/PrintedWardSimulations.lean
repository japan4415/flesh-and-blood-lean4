module

import FabCards.ThroughMon
import FabTest.CruSimulationFixtures
meta import FabCards.ThroughMon
meta import FabTest.CruSimulationFixtures

namespace FabTest.PrintedWardSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  (initial.setLife payer 30).setLife opponent 30

-- A printed Ward token survives zero damage and life loss, then prevents one damage and ceases to exist.
private def spectralShield (kind : DamageKind) (amount : Nat) : Option Bool := do
  let token ← FabCards.throughMonDB.find? ⟨"MON_104"⟩
  let ready := createTokens (board [token]) payer token.id 1
  let zone := Zone.player payer .permanent
  let [source] ← some (ready.zone zone) | none
  let untouched := (applyDamageWithPrevention ready payer kind 0).1
  let unprotected := (applyDamageWithPrevention untouched opponent kind 1).1
  let reducedLife := (execPrim unprotected payer source [] (.loseLife .controller (.const 1))).1
  let (spent, _) := applyDamageWithPrevention reducedLife payer kind amount
  let (later, _) := applyDamageWithPrevention spent payer kind 1
  return untouched.zone zone == [source] && unprotected.zone zone == [source] &&
    unprotected.lifeOf opponent == 29 && reducedLife.zone zone == [source] &&
    reducedLife.lifeOf payer == 29 && spent.zone zone == [] &&
    spent.lifeOf payer == 29 - Int.ofNat (amount - 1) &&
    (spent.zone (.player payer .graveyard)).isEmpty && later.lifeOf payer == spent.lifeOf payer - 1

#guard [.physical, .arcane, .generic].all fun kind => [1, 4].all fun amount =>
  spectralShield kind amount == some true

-- Additional destruction-based prevention from the same object is ineligible after it destroys itself.
private def oneDestruction : Bool :=
  let caster : ObjId := ⟨1⟩
  let first : ReplacementEffect :=
    { id := 3, source := caster, controller := payer, stage := .prevention, action := .wardPrevent 1 }
  let second := { first with id := 4, action := .wardPrevent 2 }
  let arcane := { first with id := 5, action := .spellvoidPrevent 3 }
  let start : ReplacementState := { event := .damage payer .arcane 6 }
  let choices := [first, second, arcane]
  let wardFirst := applyReplacementPipeline [first.id, arcane.id] choices start
  let spellvoidFirst := applyReplacementPipeline [arcane.id] choices start
  wardFirst.event == .damage payer .arcane 5 && wardFirst.destroyedSources == [caster] &&
    wardFirst.usedIds == [first.id] && spellvoidFirst.event == .damage payer .arcane 3 &&
    spellvoidFirst.destroyedSources == [caster] && spellvoidFirst.usedIds == [arcane.id]

#guard oneDestruction

end FabTest.PrintedWardSimulations
