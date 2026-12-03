module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.MaskOfMaliciousManifestations

open Fab FabCards FabTest.CruSimulationFixtures

private def savedAttack : CardDef := {
  id := ⟨"Malicious Manifestations fixture attack"⟩
  front := { name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 3 } }

private def spare : CardDef := {
  id := ⟨"Malicious Manifestations fixture spare"⟩
  front := { name := "Fixture Spare", types := [.instant] } }

private def payment : CardDef := {
  id := ⟨"Malicious Manifestations fixture payment"⟩
  front := { name := "Fixture Payment", types := [.instant] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[OUT.OUT_157, savedAttack, spare, payment]⟩
    active := some payer, turn := 3, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (fromArsenal faceDown found : Bool) : Option Bool := do
  let origin := if fromArsenal then ZoneKind.arsenal else .hand
  let destination := Zone.player payer .deck
  let (s, mask) ← placeCard board payer .head OUT.OUT_157
  let (s, cost) ← placeCard s payer origin payment
  let s := updateSingleObject s cost (fun obj => { obj with faceDown := fromArsenal && faceDown })
  let (s, middle) ← placeCard s payer .deck (if found then savedAttack else spare)
  let (s, top) ← placeCard s payer .deck spare
  let declaration := act (.activateAbility mask 0 (if fromArsenal then some cost else none))
  let preparing ← runActions s [declaration]
  let paid ← if fromArsenal then some preparing else runActions preparing [act (.pickHandCostCard cost)]
  let costInDeck ← (paid.zone destination).getLast?
  let passed ← runActions paid [act .pass]
  let (awaiting, events) ← (step 64 passed ⟨.player opponent, .pass⟩).toOption
  let reveals := events.filterMap fun
    | .revealed p id _ => if p == payer then some id else none
    | _ => none
  let remaining := awaiting.zone destination
  let settled ← runActions awaiting [⟨.chance, .shuffleOrder remaining.reverse⟩]
  return OUT.OUT_157.wfBool && (legalActions s).contains declaration &&
    (paid.cardDefOf? costInDeck).any (·.id == payment.id) &&
    (paid.zone (.player payer origin)).isEmpty && (paid.locate mask).isNone &&
    ((paid.poolOf payer).actionPoints == 0 && (paid.poolOf payer).resources == 0) &&
    reveals == (if found then [top, middle] else [top, middle, costInDeck]) &&
    awaiting.pending.head? == some (.chanceShuffle destination) &&
    (settled.zone (.player payer .hand)).any (fun id => (settled.cardDefOf? id).any (·.id == savedAttack.id)) == found &&
    settled.zone destination == remaining.reverse && (settled.poolOf payer).actionPoints == 1

#guard scenario false false true == some true
#guard scenario true true true == some true
#guard scenario true false false == some true

end FabTest.MaskOfMaliciousManifestations
