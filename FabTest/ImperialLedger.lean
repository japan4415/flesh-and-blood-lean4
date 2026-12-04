module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.ImperialLedger

open Fab FabCards FabTest.CruSimulationFixtures

private def ledger := DYN.DYN_241_R
private def filler : CardDef := {
  id := ⟨"Imperial Ledger fixture"⟩, front := { name := "Deck Card", types := [.action] } }

private def hero (royal : Bool) : CardDef := {
  id := ⟨if royal then "Royal Ledger fixture" else "Common Ledger fixture"⟩
  front := {
    name := "Collector", types := [.hero], life := some 20
    supertypes := if royal then [.talent .royal] else [] } }

private def scenario (royal : Bool) : Option Bool := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[ledger, filler, hero royal, DYN.DYN_243, CRU.CRU_197]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }
  let (s, _) ← placeCard s payer .hero (hero royal)
  let (s, _) ← placeCard s opponent .deck filler
  let (s, item) ← addObject s (.player payer .permanent) {
    kind := .card ⟨s.nextId⟩ ledger.id, owner := opponent, controller := payer, timestamp := ⟨0⟩ }
  let waiting ← runActions s [⟨.player payer, .activateAbility item 0⟩]
  let zone := Zone.player opponent .deck
  let deck := waiting.zone zone
  let paid ← runActions waiting [⟨.chance, .shuffleOrder deck.reverse⟩]
  let resolved ← runActions paid passBoth
  let [coin] := resolved.zone (.player payer .permanent) | none
  let expected := if royal then DYN.DYN_243.id else CRU.CRU_197.id
  return ledger.wfBool && waiting.locate item == none && waiting.pending.head? == some (.chanceShuffle zone) &&
    deck.length == 2 && deck.any (fun id => (waiting.cardDefOf? id).any (·.id == ledger.id)) &&
    (paid.poolOf payer).actionPoints == 0 && (paid.zone (.player payer .permanent)).isEmpty &&
    resolved.zone zone == deck.reverse && (resolved.cardDefOf? coin).any (·.id == expected)

#guard scenario true == some true
#guard scenario false == some true

end FabTest.ImperialLedger
