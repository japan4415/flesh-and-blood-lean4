module

import FabCards.DYN
import FabCards.OUT
import Fab.Invariant.Info
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabCards.OUT
meta import Fab.Invariant.Info
meta import FabTest.CruSimulationFixtures

namespace FabTest.RangerArsenalSupport

open Fab FabCards FabTest.CruSimulationFixtures

private def arrow := DYN.DYN_165_R
private def duplicateArrow := DYN.DYN_166_Y
private def anotherArrow := OUT.OUT_115_R
private def spare := WTR.WTR_203_R
private def heatSeeker := DYN.DYN_153_R
private def bow := DYN.DYN_151
private def blocker : CardDef :=
  { id := ⟨"fixture-ranger-blocker"⟩, front := { name := "Fixture blocker", types := [.block], defense := some 8 } }

private def ally : CardDef :=
  { id := ⟨"fixture-hornet-attacker"⟩
    front := {
      name := "Fixture ally", types := [.action], subtypes := [.ally], power := some 3, life := some 1
      abilities := [.activated .action true { actionPoints := 1 } [] none false { body := .prim .allyAttack }] } }

private def board (cards : List CardDef) (active : PlayerId := payer) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[arrow, duplicateArrow, anotherArrow, spare, heatSeeker, bow, blocker, ally] ++ cards⟩,
    turn := 4, active := some active, turnOrder := [payer, opponent], phase := .actionPhase,
    pending := [.priority active 0] }
  let resources : AssetPool := { resources := 15, actionPoints := 4 }
  (((s.setLife payer 30).setLife opponent 30).setPool payer resources).setPool opponent resources

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def isCard (s : GameState) (id : ObjId) (card : CardDef) : Bool :=
  (s.cardDefOf? id).any (·.id == card.id)

private def trench (hidden : Bool) : Option Bool := do
  let card := OUT.OUT_094
  let (s, gear) ← placeCard (board [card]) payer .chest card
  let (s, top) ← placeCard s payer .deck spare
  let (s, id) ← placeCard s payer .arsenal arrow
  let s := updateSingleObject s id (fun obj => { obj with faceDown := hidden })
  let ability := act (.activateAbility gear 0 (some id))
  if !hidden then return !(legalActions s).contains ability
  let paid ← runActions s [ability]
  let last ← (paid.zone (.player payer .deck)).getLast?
  let done ← runActions paid passBoth
  return paid.zone (.player payer .arsenal) == [] &&
    paid.zone (.player payer .deck) == [top, last] && isCard paid last arrow &&
    (paid.obj? last).any (·.faceDown) && (paid.poolOf payer).resources == 15 &&
    (done.poolOf payer).resources == 16 && !(legalActions done).contains ability

#guard trench false == some true && trench true == some true

private def abyssalDepths (moveCards : Bool) : Option Bool := do
  let card := OUT.OUT_095
  let (s, gear) ← placeCard (board [card]) payer .weapon card
  let (s, _) ← placeCard s payer .deck spare
  let (s, _) ← placeCard s payer .deck spare
  let (s, id) ← placeCard s payer .graveyard arrow
  let (s, duplicate) ← placeCard s payer .graveyard duplicateArrow
  let (s, different) ← placeCard s payer .graveyard anotherArrow
  let (s, nonArrow) ← placeCard s payer .graveyard spare
  let paid ← runActions s [act (.activateAbility gear 0)]
  let choosing ← runActions paid passBoth
  let first ← runActions choosing [act (.pickShuffleCard (some id))]
  let further := if moveCards then [act (.pickShuffleCard (some different))] else []
  let waiting ← runActions (if moveCards then first else choosing) (further ++ [act (.pickShuffleCard none)])
  return (paid.locate gear).isNone && (paid.poolOf payer).resources == 12 &&
    (legalActions choosing).contains (act (.pickShuffleCard (some duplicate))) &&
    !(legalActions choosing).contains (act (.pickShuffleCard (some nonArrow))) &&
    !(legalActions first).contains (act (.pickShuffleCard (some duplicate))) &&
    waiting.pending.head? == some (.chanceShuffle (.player payer .deck)) &&
    (waiting.zone (.player payer .deck)).length == (if moveCards then 4 else 2) &&
    (waiting.zone (.player payer .graveyard)).contains duplicate

#guard [false, true].all fun move => abyssalDepths move == some true

private def rustlingLeaves (arrowTop occupied : Bool) : Option Bool := do
  let card := OUT.OUT_096
  let (s, gear) ← placeCard (board [card]) payer .weapon card
  let topCard := if arrowTop then arrow else spare
  let (s, top) ← placeCard s payer .deck topCard
  let (s, stored) ← if occupied then placeCard s payer .arsenal spare else some (s, ⟨0⟩)
  let paid ← runActions s (act (.activateAbility gear 0) :: passBoth.take 1)
  let (done, events) ← (step 64 paid (other .pass)).toOption
  let loaded := arrowTop && !occupied
  let actual := done.zone (.player payer .arsenal)
  return events.contains (.revealed payer top topCard.id) &&
    (done.locate gear).isNone == arrowTop && (done.locate top).isNone == loaded &&
    (if occupied then actual == [stored] else if loaded then
      actual.any (fun id => isCard done id arrow && (done.obj? id).any (!·.faceDown))
      else actual.isEmpty)

#guard [false, true].all fun arrowTop => [false, true].all fun occupied =>
  rustlingLeaves arrowTop occupied == some true

private def driftwood (occupied : Bool) : Option Bool := do
  let card := OUT.OUT_098
  let (s, gear) ← placeCard (board [card]) payer .weapon card
  let (s, first) ← placeCard s payer .deck spare
  let (s, _) ← if occupied then placeCard s payer .arsenal arrow else some (s, ⟨0⟩)
  let paid ← runActions s [act (.activateAbility gear 0)]
  let done ← runActions paid passBoth
  let deck := done.zone (.player payer .deck)
  return (paid.locate gear).isNone && (done.zone (.player payer .arsenal)).isEmpty &&
    deck.head? == some first && deck.length == (if occupied then 2 else 1) &&
    (if occupied then deck.getLast?.any (fun id => isCard done id arrow && (done.obj? id).any (·.faceDown))
     else true)

#guard [false, true].all fun occupied => driftwood occupied == some true

private def launchAttack (s : GameState) (useAlly : Bool) : Option (GameState × ObjId) := do
  let (s, source) ← if useAlly then
    (placeCard s opponent .permanent ally).map fun (board, id) =>
      (updateSingleObject board id (fun obj => { obj with life := some 1 }), id)
    else placeInHand s opponent spare
  let launch := if useAlly then ActionKind.activateAbility source 0 else .playCard source
  let attacking ← runActions s (other launch :: passBoth.reverse ++ passBoth.reverse)
  return (attacking, source)

private def crest (target : PlayerId) : Option Bool := do
  let card := OUT.OUT_099
  let (s, gear) ← placeCard (board [card] opponent) payer .head card
  let (s, top) ← placeCard s target .deck arrow
  let (attacking, _) ← launchAttack s false
  let defended ← runActions attacking [act (.defendCard gear), act .defendDone]
  let [trigger] := defended.pendingTriggers | none
  let choosing ← runActions defended [other (.pickTriggerStart payer)]
  let (declared, events) ← (step 64 choosing (act (.pickTrigger trigger.id (some target)))).toOption
  let layer ← (declared.zone .stack).head?
  let viewing ← runActions declared passBoth.reverse
  let done ← runActions viewing [act (.pickShuffleCard none)]
  return events.contains (.targetedHero layer target) &&
    (view payer viewing).selectionChoices == [(top, arrow.id)] &&
    (view opponent viewing).selectionChoices.isEmpty &&
    done.zone (.player target .deck) == [top]

#guard [payer, opponent].all fun target => crest target == some true

private def hornet (arrowTop useAlly : Bool) : Option Bool := do
  let card := DYN.DYN_152
  let (s, gear) ← placeCard (board [card] opponent) payer .arms card
  let (s, bottom) ← placeCard s payer .deck anotherArrow
  let topCard := if arrowTop then arrow else spare
  let (s, top) ← placeCard s payer .deck topCard
  let (attacking, _) ← launchAttack s useAlly
  let defended ← runActions attacking [act (.defendCard gear), act .defendDone]
  let triggered ← resolveSingleTrigger defended
  let resolved ← if arrowTop && useAlly then runActions triggered passBoth.reverse else some triggered
  return resolved.lifeOf opponent == (if arrowTop && !useAlly then 29 else 30) &&
    resolved.zone (.player payer .deck) == (if arrowTop then [top, bottom] else [bottom, top]) &&
    (if arrowTop && useAlly then resolved.combat.isNone &&
      (resolved.zone (.player opponent .graveyard)).any (fun id => isCard resolved id ally)
      else resolved.combat.isSome)

#guard [false, true].all fun arrowTop => [false, true].all fun useAlly =>
  hornet arrowTop useAlly == some true

private def seekHeat (hit occupied : Bool) : Option Bool := do
  let (s, _) ← placeCard (board []) payer .weapon bow
  let (s, id) ← placeCard s payer .arsenal heatSeeker
  let (s, top) ← placeCard s payer .deck spare
  let (s, block) ← placeInHand s opponent blocker
  let attacking ← runActions s (act (.playCard id) :: passBoth ++ passBoth)
  let blocking := if hit then [] else [other (.defendCard block)]
  let damage ← runActions attacking (blocking ++ [other .defendDone] ++ passBoth ++ passBoth)
  let processed ← if hit then resolveSingleTrigger damage else some damage
  let (processed, filling) ← if occupied then placeCard processed payer .arsenal arrow else some (processed, ⟨0⟩)
  let (endPhase, _) ← (advance 64 { processed with pending := [.endPhaseStart payer] } []).toOption
  let resolved ← if hit then do
    let [trigger] := endPhase.pendingTriggers | none
    runActions endPhase [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
    else some endPhase
  let loaded := hit && !occupied
  let actual := resolved.zone (.player payer .arsenal)
  return (actual.any (fun id => isCard resolved id spare && (resolved.obj? id).any (!·.faceDown))) == loaded &&
    (if occupied then actual == [filling] else true) &&
    (if loaded then (resolved.locate top).isNone else (processed.locate top).isSome)

#guard [false, true].all fun hit => [false, true].all fun occupied => seekHeat hit occupied == some true

#guard [OUT.OUT_094, OUT.OUT_095, OUT.OUT_096, OUT.OUT_098, OUT.OUT_099, DYN.DYN_152, heatSeeker].all (·.front.wfBool)

end FabTest.RangerArsenalSupport
