module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.SeaRemainingCardEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def setup (cards : List CardDef) : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((state.setLife payer 20).setLife opponent 23).setPool payer { actionPoints := 1, resources := 3 }

private def act (kind : ActionKind) (who : PlayerId := payer) : Action := ⟨.player who, kind⟩

private def hero (name : String) (pirate : Bool) : CardDef :=
  { id := ⟨name⟩, front := {
    name, types := [.hero], life := some 20, intellect := some 4,
    supertypes := if pirate then [.class_ .pirate] else [] } }

private def yellow : CardDef :=
  { id := ⟨"Sea Yellow Fixture"⟩, front := {
    name := "Sea Yellow Fixture", types := [.action], color := some .yellow, cost := some {} } }

private def blue : CardDef :=
  { id := ⟨"Sea Blue Fixture"⟩, front := {
    name := "Sea Blue Fixture", types := [.action], color := some .blue, cost := some {} } }

private def fixtureAura : CardDef :=
  { id := ⟨"Sea Aura Fixture"⟩, front := {
    name := "Sea Aura Fixture", types := [.action], subtypes := [.aura], cost := some {} } }

private def run (s : GameState) (p : PlayerId) (source : ObjId) (effects : List Effect) :
    Option (GameState × List Event) :=
  (advance 64 { s with pending := [.run p source false [] effects, .priority p 0] } []).toOption

private def denyRedemption : Option Bool := do
  let card := SEA.SEA_254_R
  let (s, striker) ← placeInHand (setup [card]) payer card
  let shield := Effect.prim (.preventNextDamage .controller (.const 2) .thisTurn (some .arcane))
  let (s, _) ← run s opponent striker [shield]
  let started ← runActions { s with pending := [.priority payer 0] } (act (.playCard striker) :: passBoth)
  let resolved ← resolveSingleTrigger started
  let (s, reaction) ← placeInHand (setup [card]) payer card
  let limited ← runActions s (act (.activateAbility reaction 1) :: passBoth)
  let gains := [
    Effect.prim (.gainLife .controller (.const 2)),
    Effect.prim (.gainLife (.seated opponent) (.const 1)) ]
  let (refused, _) ← run limited payer reaction gains
  let (expired, _) ← run limited.finishTurnEffects payer reaction gains
  return card.wfBool && resolved.lifeOf opponent == 22 &&
    (resolved.activeReplacements.any (fun effect => effect.action == .shieldPrevent 2 (some .arcane))) &&
    (limited.zone (.player payer .graveyard)).length == 1 &&
    refused.lifeOf payer == 20 && refused.lifeOf opponent == 23 &&
    expired.lifeOf payer == 22 && expired.lifeOf opponent == 24

private def surfaceShaking : Option Bool := do
  let card := SEA.SEA_251_B
  let surge := WTR.WTR_075
  let (s, source) ← placeInHand (setup [card, surge, yellow, blue]) payer card
  let entered ← runActions s (act (.playCard source) :: passBoth)
  let ready ← resolveSingleTrigger entered
  let surges := (ready.zone (.player payer .permanent)).filter (fun id =>
    (ready.objectFace? id).any (·.name == "Seismic Surge"))
  let (s, bottom) ← placeInHand ready payer blue
  let (s, _) ← placeInHand s payer blue
  let (s, _) ← placeCard s payer .deck yellow
  let (s, _) ← placeCard s payer .deck yellow
  let (phase, _) ← (advance 64 { s with pending := [.actionPhaseStart payer] } []).toOption
  let candidates := phase.pendingTriggers
  let boundary ← candidates.find? (fun trigger => trigger.sourceLki.name == "Surface Shaking")
  let choosing ← runActions phase [act (.pickTriggerStart payer)]
  let stacked ← (candidates.filter (·.id != boundary.id)).foldlM
    (fun state trigger => runActions state [act (.pickTrigger trigger.id)]) choosing
  let cycling ← runActions stacked (act (.pickTrigger boundary.id) :: passBoth)
  let done ← runActions cycling [act (.pickShuffleCard (some bottom)), act (.pickShuffleCard none)]
  return card.wfBool && surges.length == 3 && (done.zone (.player payer .hand)).length == 2 &&
    (done.zone (.player payer .deck)).length == 2 &&
    (done.objectFace? ((done.zone (.player payer .deck)).getLastD ⟨0⟩)).any (·.color == some .blue)

private def clapInIrons : Option Bool := do
  let card := SEA.SEA_209_B
  let pirate := hero "Sea Pirate Hero" true
  let other := hero "Sea Non-Pirate Hero" false
  let (s, victim) ← placeCard (setup [card, pirate, other]) opponent .hero pirate
  let (s, friendly) ← placeCard s payer .hero other
  let prepared := updateSingleObject s victim (fun object => { object with tapped := true })
  let (s, source) ← placeInHand prepared payer card
  let entered ← runActions s (act (.playCard source) :: passBoth)
  let [trigger] := entered.pendingTriggers | none
  let declaring ← runActions entered [act (.pickTriggerStart payer)]
  let select (id : ObjId) := act (.pickTrigger trigger.id none (some id))
  let resolved ← runActions declaring (select victim :: passBoth)
  let (left, _) := destroyManyObjs resolved [trigger.source]
  return card.wfBool && !(legalActions declaring).contains (select friendly) &&
    (resolved.obj? victim).any (·.tapped) && resolved.untapForbidden victim && !(left.untapForbidden victim)

private def escalateBloodshed : Option Bool := do
  let card := SEA.SEA_253_R
  let (s, aura) ← placeCard (setup [card, blue]) payer .permanent card
  let (s, _) ← placeCard s opponent .deck blue
  let (s, _) ← placeCard s opponent .deck blue
  let (starting, _) ← (advance 64 {
    s with active := some opponent, phase := .startPhase, pending := [.actionPhaseStart opponent] } []).toOption
  let [start] := starting.pendingTriggers | none
  let (drawing, _) ← run { s with active := some opponent } opponent aura
    [.prim (.draw .controller (.const 2))]
  let inputs := drawing.pendingTriggers.map (·.effect)
  let (penalized, _) ← run drawing payer aura inputs
  let (otherPhase, _) ← run { s with phase := .endPhase } opponent aura
    [.prim (.draw .controller (.const 2))]
  return card.wfBool && start.effect == .prim (.draw (.seated opponent) (.const 1)) &&
    (drawing.zone (.player opponent .hand)).length == 2 && drawing.pendingTriggers.length == 2 &&
    penalized.lifeOf opponent == 21 && penalized.lifeOf payer == 20 &&
    otherPhase.pendingTriggers.isEmpty

private def riddleWithRegret : Option Bool := do
  let card := SEA.SEA_256_R
  let (s, _riddle) ← placeCard (setup [card, fixtureAura]) payer .permanent card
  let (s, _one) ← placeCard s opponent .permanent fixtureAura
  let (s, _two) ← placeCard s opponent .permanent fixtureAura
  let (s, third) ← placeCard s opponent .permanent fixtureAura
  let ended := beginEndPhase { s with active := some opponent } opponent []
  let [trigger] := ended.pendingTriggers | none
  let destroyed := (destroyManyObjs ended [third]).1
  let (settled, _) ← run destroyed payer trigger.source [trigger.effect]
  return card.wfBool && settled.lifeOf opponent == 20 && settled.lifeOf payer == 20 &&
    (settled.obj? trigger.source).isNone

private def heraldOfSekem (leaves : Bool) : Option Bool := do
  let card := SEA.SEA_260_R
  let ally := { fixtureAura with front := { fixtureAura.front with subtypes := [.ally], life := some 3 } }
  let recipient := if leaves then ally else hero "Sea Target Hero" false
  let zone := if leaves then ZoneKind.permanent else .hero
  let (s, target) ← placeCard (setup [card, recipient, yellow, blue]) opponent zone recipient
  let (s, attack) ← placeInHand s payer card
  let (s, paid) ← placeInHand s payer yellow
  let (s, rejected) ← placeInHand s payer blue
  let actions := [act (.playCard attack)] ++ (if leaves then [act (.pickHeroTarget opponent)] else []) ++ passBoth
  let attacking ← runActions s actions
  let [trigger] := attacking.pendingTriggers | none
  let ready ← runActions attacking [act (.pickTriggerStart payer), act (.pickTrigger trigger.id none (some target))]
  let ready := if leaves then (destroyManyObjs ready [target]).1 else ready
  let offer ← runActions ready passBoth
  let paidState ← runActions offer [act (.pickShuffleCard (some paid)), act (.pickShuffleCard none)]
  let declined ← runActions offer [act (.pickShuffleCard none)]
  return card.wfBool && !(legalActions offer).contains (act (.pickShuffleCard (some rejected))) &&
    paidState.lifeOf opponent == (if leaves then 23 else 21) && (paidState.zone (.player payer .soul)).length == 1 &&
    declined.lifeOf opponent == 23 && (declined.zone (.player payer .soul)).isEmpty

#guard denyRedemption == some true
#guard surfaceShaking == some true
#guard clapInIrons == some true
#guard escalateBloodshed == some true
#guard riddleWithRegret == some true
#guard heraldOfSekem false == some true
#guard heraldOfSekem true == some true

end FabTest.SeaRemainingCardEffects
