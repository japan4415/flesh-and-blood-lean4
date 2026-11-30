module

import FabCards.MPA
import FabCards.MPW
import FabCards.OMN
import FabCards.SEA
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabCards.MPW
meta import FabCards.OMN
meta import FabCards.SEA
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.TapPaymentSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 4, phase := .actionPhase
      active := some payer, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 1 }

private def sword : CardDef :=
  { id := ⟨"tap-payment-test-sword"⟩
    front := { name := "Sword fixture", types := [.weapon], subtypes := [.sword, .oneHanded],
               power := some 2 } }

private def notASword : CardDef :=
  { id := ⟨"tap-payment-test-dagger"⟩
    front := { name := "Dagger fixture", types := [.weapon], subtypes := [.dagger, .oneHanded] } }

private def hala (hero : CardDef) : Option Bool := do
  let (s, id) ← placeCard (board [hero, sword, notASword]) payer .hero hero
  let (s, owned) ← placeCard s payer .weapon sword
  let (s, foe) ← placeCard s opponent .weapon sword
  let (ready, invalid) ← placeCard s payer .weapon notASword
  let activate (target : ObjId) : Action := ⟨.player payer, .activateAbility id 0 (some target)⟩
  let offered := legalActions ready
  let (paid, events) ← (step 64 ready (activate owned)).toOption
  let resolved ← runActions paid passBoth
  let (removed, _) ← moveObj paid owned (.player payer .graveyard) .top false
  let fizzled ← runActions removed passBoth
  let next ← (advance 64 { resolved with pending := [.endTurnCleanup payer] } []).toOption
  return offered.contains (activate owned) && !offered.contains (activate foe) &&
    !offered.contains (activate invalid) && events.contains (.tapped payer id) &&
    (paid.obj? id).any (·.tapped) && (resolved.obj? id).any (·.tapped) &&
    !(legalActions resolved).contains (activate owned) &&
    (resolved.poolOf payer) == { resources := 1, actionPoints := 1 } &&
    (resolved.obj? owned).any (fun obj => obj.counterCount .plusOnePower == 1) &&
    (resolved.obj? foe).any (fun obj => obj.counterCount .plusOnePower == 0) &&
    fizzled.sharpenedThisTurn.isEmpty && (fizzled.obj? id).any (·.tapped) &&
    (fizzled.poolOf payer).actionPoints == 1 &&
    (next.1.obj? id).any (fun obj => !obj.tapped)

#guard hala FabCards.MPW.MPW_003 == some true
#guard hala FabCards.MPW.MPW_004 == some true

private def shield (card : CardDef) (slot : ZoneKind) : Option Bool := do
  let hero := FabCards.MPW.MPW_004
  let otherArmor := if slot == .head then FabCards.OMN.OMN_212 else FabCards.OMN.OMN_209
  let otherSlot := if slot == .head then ZoneKind.legs else .head
  let (ready, id) ← placeCard (board [card, hero, otherArmor]) payer .hero hero
  let (ready, source) ← placeCard ready payer slot card
  let (ready, other) ← placeCard ready payer otherSlot otherArmor
  let activation : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let (paid, events) ← (step 64 ready activation).toOption
  let prepared ← runActions paid passBoth
  let hit := (applyDamageWithPrevention prepared payer .arcane 3).1
  return events.contains (.tapped payer id) && (paid.obj? id).any (·.tapped) &&
    (paid.locate source).isNone &&
    !(legalActions prepared).contains ⟨.player payer, .activateAbility other 0 none⟩ &&
    (prepared.poolOf payer) == ready.poolOf payer && hit.lifeOf payer == 28

#guard [(FabCards.OMN.OMN_209, .head), (FabCards.OMN.OMN_210, .chest),
  (FabCards.OMN.OMN_211, .arms), (FabCards.OMN.OMN_212, .legs)].all fun (card, slot) =>
  shield card slot == some true

private def knocker : Option Bool := do
  let hero := FabCards.MPW.MPW_004
  let item := FabCards.SEA.SEA_182
  let (s, id) ← placeCard (board [hero, item]) payer .hero hero
  let (s, source) ← placeCard s payer .chest item
  let spent ← runActions s (⟨.player payer, .activateAbility source 0 none⟩ :: passBoth)
  return (spent.obj? id).any (·.tapped) && (spent.locate source).isNone &&
    (spent.poolOf payer).resources == (s.poolOf payer).resources + 1

#guard knocker == some true

private def mortimer (hero : CardDef) : Option Bool := do
  let disease := FabCards.OUT.OUT_235
  let silver := FabCards.EVR.EVR_195
  let (s, id) ← placeCard (board [hero, disease, silver]) payer .hero hero
  let (s, ours) ← placeCard s payer .permanent disease
  let (s, theirs) ← placeCard s opponent .permanent disease
  let activation : Action := ⟨.player payer, .activateAbility id 0 none⟩
  let resolved ← runActions s (activation :: passBoth)
  return (resolved.obj? id).any (·.tapped) && !(legalActions resolved).contains activation &&
    (resolved.obj? theirs).isNone && (resolved.obj? ours).isSome &&
    controlledPermanentCount resolved payer silver.id == 1

#guard mortimer FabCards.MPA.MPA_002 == some true
#guard mortimer FabCards.MPA.MPA_003 == some true

end FabTest.TapPaymentSimulations
