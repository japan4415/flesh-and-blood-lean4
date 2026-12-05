module

import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.SharedInstrumentAndEquipmentSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def filler := WTR.WTR_203_R

private def hero : CardDef :=
  { id := ⟨"fixture-bard-equipment-hero"⟩
    front := { name := "Fixture hero", types := [.hero], intellect := some 4, life := some 30 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨hero :: filler :: cards⟩, active := some payer, turn := 1
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 6 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def instrument (card token : CardDef) (slot : ZoneKind) : Option Bool := do
  let (s, source) ← placeCard (board [card, token]) payer slot card
  let paid ← runActions s [act (.activateAbility source 0)]
  let passed ← runActions paid [act .pass]
  let (result, events) ← (step 64 passed ⟨.player opponent, .pass⟩).toOption
  let creators := events.filterMap fun
    | .tokenCreated creator _ created => if created == token.id then some creator else none
    | _ => none
  return (paid.locate source).isNone && (paid.poolOf payer).actionPoints == 1 &&
    (result.poolOf payer).actionPoints == 2 && creators == [payer, opponent] &&
    controlledPermanentCount result payer token.id == 1 &&
    controlledPermanentCount result opponent token.id == 1

#guard instrument TCC.TCC_052 TCC.TCC_107 .chest == some true
#guard instrument TCC.TCC_053 TCC.TCC_105 .arms == some true
#guard instrument TCC.TCC_054 WTR.WTR_225 .legs == some true

private def encore : Option Bool := do
  let card := TCC.TCC_061_Y
  let eligible := TCC.TCC_057_R
  let (s, source) ← placeInHand (board [card, eligible]) payer card
  let (s, reward) ← placeCard s payer .graveyard eligible
  let (s, wrongClass) ← placeCard s payer .graveyard filler
  let (s, wrongType) ← placeCard s payer .graveyard card
  let (s, rival) ← placeCard s opponent .graveyard eligible
  let choosing ← runActions s (act (.playCard source) :: passBoth)
  let pick (card : ObjId) := act (.pickShuffleCard (some card))
  let available := legalActions choosing
  let done ← runActions choosing [pick reward, act (.pickShuffleCard none)]
  return !available.contains (pick wrongClass) && !available.contains (pick wrongType) &&
    !available.contains (pick rival) && !available.contains (act (.pickShuffleCard none)) &&
    (done.zone (.player payer .hand)).any (fun id => (done.cardDefOf? id).any (·.id == eligible.id)) &&
    (done.poolOf payer).actionPoints == 2

#guard encore == some true

private def openingEquipment : Option Bool := do
  let crown := DYN.DYN_234
  let shield := DYN.DYN_026
  let gold := DYN.DYN_243
  let (s, wearer) ← placeCard (board [crown, shield, gold]) payer .hero hero
  let (s, rival) ← placeCard s opponent .hero hero
  let (s, royals) ← placeCard s payer .head crown
  let (s, buckler) ← placeCard s payer .weapon shield
  let (next, _) ← (advance 64 { s with pending := [.openingDraws, .priority payer 0] } []).toOption
  let removed := (destroyObjToGraveyard next royals).1
  let royal (s : GameState) (id : ObjId) := (s.characteristics id).any (·.supertypes.contains (.talent .royal))
  return royal s wearer && !royal s rival && !royal removed wearer &&
    controlledPermanentCount s payer gold.id == 0 && controlledPermanentCount next payer gold.id == 1 &&
    objEffectiveDefense s buckler == some 3 && objEffectiveDefense next buckler == some 1 &&
    (next.obj? buckler).any (fun obj => obj.counterCount .minusOneDefense == 2)

#guard openingEquipment == some true

private def tessen (hasHand : Bool) : Option Bool := do
  let card := DYN.DYN_235
  let bottomed := TCC.TCC_057_R
  let (s, source) ← placeCard (board [card, bottomed]) payer .weapon card
  let (s, stored) ← placeCard s payer .arsenal filler
  let (s, _) ← placeCard s payer .deck filler
  let (s, cardInHand) ← if hasHand then placeInHand s payer bottomed else some (s, source)
  let paid ← runActions s [act (.activateAbility source 0)]
  let resolved ← runActions paid passBoth
  let done ← if hasHand then
      runActions resolved [act (.pickShuffleCard (some cardInHand)), act (.pickShuffleCard none)]
    else some resolved
  let deck := done.zone (.player payer .deck)
  return (paid.locate source).isNone && (paid.poolOf payer).resources == 5 &&
    (done.zone (.player payer .arsenal)) == [stored] &&
    (done.zone (.player payer .hand)).length == (if hasHand then 1 else 0) &&
    deck.length == 1 &&
    deck.any (fun id => (done.cardDefOf? id).any (·.id == if hasHand then bottomed.id else filler.id))

#guard [false, true].all fun hand => tessen hand == some true

private def monstrousVeil : Option Bool := do
  let card := HVY.HVY_010
  let (s, source) ← placeCard (board [card]) payer .head card
  let (s, _) ← placeCard s payer .deck filler
  let paid ← runActions s [act (.activateAbility source 0)]
  let passed ← runActions paid [act .pass]
  let (done, events) ← (step 64 passed ⟨.player opponent, .pass⟩).toOption
  return (paid.locate source).isNone && (done.poolOf payer).actionPoints == 2 &&
    (done.zone (.player payer .hand)).isEmpty &&
    events.any (fun | .drawn seat _ => seat == payer | _ => false) &&
    events.any (fun | .discarded seat _ => seat == payer | _ => false)

#guard monstrousVeil == some true

end FabTest.SharedInstrumentAndEquipmentSimulations
