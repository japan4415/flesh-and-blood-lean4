module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.BanishActivationCosts

open Fab FabCards FabTest.CruSimulationFixtures

private def plain := WTR.WTR_203_R

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨plain :: cards⟩, active := some payer, turn := 4,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { resources := 1 }

private def act (choice : ActionKind) : Action := ⟨.player payer, choice⟩

private def radiant (gear : CardDef) (zone : ZoneKind) : Option Bool := do
  let (empty, equipment) ← placeCard (board [gear]) payer zone gear
  let activation := act (.activateAbility equipment 0)
  let (s, soul) ← placeCard empty payer .soul plain
  let (s, spare) ← placeCard s payer .soul plain
  let (s, otherSoul) ← placeCard s opponent .soul plain
  let choosing ← runActions s [activation]
  let select (choice : Option ObjId) := act (.pickShuffleCard choice)
  let (paid, events) ← (step 64 (← runActions choosing [select (some soul)]) (select none)).toOption
  let guarded ← runActions paid passBoth
  let (first, _) := applyDamageWithPrevention guarded payer .physical 1
  let (second, _) := applyDamageWithPrevention first payer .arcane 3
  let (nextTurn, _) ← microStep { guarded with pending := [.endTurnCleanup payer] }
  let (expired, _) := applyDamageWithPrevention nextTurn payer .physical 3
  let wasBanishment := events.countP fun
    | .banished owner _ false (some cause) => owner == payer && cause == payer
    | _ => false
  return gear.wfBool && !(legalActions empty).contains activation &&
    !(legalActions choosing).contains (select (some otherSoul)) && !(legalActions choosing).contains (select none) &&
    choosing.locate equipment == some (.player payer zone) && choosing.locate soul == some (.player payer .soul) &&
    paid.locate equipment == none && paid.locate soul == none && paid.locate spare == some (.player payer .soul) &&
    (paid.zone (.player payer .banished)).length == 2 && wasBanishment == 2 &&
    first.lifeOf payer == 40 && second.lifeOf payer == 38 && expired.lifeOf payer == 37

#guard [(DTD.DTD_075, ZoneKind.head), (DTD.DTD_076, .chest), (DTD.DTD_077, .arms), (DTD.DTD_078, .legs)].all
  fun (gear, zone) => radiant gear zone == some true

private def grimoire : Option Bool := do
  let card := DTD.DTD_136
  let token := DTD.DTD_233
  let (s, source) ← placeCard (board [card, token]) payer .weapon card
  let unpaid := s.setPool payer {}
  let activation := act (.activateAbility source 0)
  let paid ← runActions s [activation]
  let done ← runActions paid passBoth
  let (debt, _) := applyBloodDebt done payer
  return card.wfBool && !(legalActions unpaid).contains activation &&
    paid.locate source == none && (paid.poolOf payer).resources == 0 &&
    controlledPermanentCount paid payer token.id == 0 && controlledPermanentCount done payer token.id == 1 &&
    bloodDebtCount done payer == 1 && debt.lifeOf payer == 39

#guard grimoire == some true

end FabTest.BanishActivationCosts
