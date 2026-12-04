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

private def jackPirate (quick : Bool) : Option Bool := do
  let jack := if quick then SEA.SEA_202_R else SEA.SEA_201_R
  let nimblism := WTR.WTR_219_Y
  let prize : CardDef := { fixtureAura with front := { fixtureAura.front with
    subtypes := [if quick then .ally else .item], life := if quick then some 3 else none,
    power := if quick then some 2 else none } }
  let (s, target) ← placeCard (setup [jack, nimblism, prize]) opponent .permanent prize
  let prepared := updateSingleObject s target (fun object => { object with tapped := true })
  let (s, payment) ← placeCard prepared payer .graveyard nimblism
  let (s, source) ← placeInHand s payer jack
  let actions := [act (.playCard source)] ++ (if quick then [act (.pickHeroTarget opponent)] else []) ++ passBoth
  let attacking ← runActions s actions
  let offered ← resolveSingleTrigger attacking
  let paid ← runActions offered [act (.pickShuffleCard (some payment)), act (.pickShuffleCard none)]
  let link ← paid.combat.bind CombatChain.activeLink?
  let defending ← runActions paid passBoth
  let hit ← runActions defending (act .defendDone opponent :: passBoth ++ passBoth)
  let stolen ← resolveSingleTrigger hit
  let (returned, _) ← (advance 64 { stolen with pending := [.endPhaseStart payer] } []).toOption
  return jack.wfBool && linkAttackPower paid link == 4 && link.grantedKeywords.contains .goAgain &&
    (paid.zone (.player payer .banished)).length == 1 &&
    stolen.locate target == some (.player payer .permanent) &&
    (stolen.obj? target).any (fun object => object.owner == opponent && object.tapped == !quick) &&
    returned.locate target == some (.player opponent .permanent) && returned.phase == .endPhase

private def perchedJack (free : Bool) : Option Bool := do
  let base := SEA.Meta.SEA_124_meta
  let parrot := { base with front := { base.front with abilities :=
    [.triggered .onEquipped false none none { body := .prim (.gainLife .controller (.const 1)) }] } }
  let other := SEA.Meta.SEA_003_meta
  let sword := WTR.WTR_115
  let (s, id) ← placeCard (setup [parrot, sword, other]) opponent .weapon parrot
  let (s, _) ← placeCard s payer .weapon sword
  let tapped := updateSingleObject s id (fun object => { object with tapped := true })
  let s ← if free then some tapped else (placeCard tapped payer .weapon other).map Prod.fst
  let take := Effect.prim (.permanentControl (.stealUntilActionPhaseEnd (.seated opponent)
    { subtypes := [.ally] } true))
  let (taken, _) ← run s payer id [take]
  let (retired, _) ← (advance 64 { taken with pending := [.endPhaseStart payer] } []).toOption
  return taken.locate id == some (.player (if free then payer else opponent) .weapon) &&
    taken.pendingTriggers.length == (if free then 1 else 0) &&
    (taken.obj? id).any (fun obj => obj.owner == opponent && !obj.tapped) &&
    retired.locate id == some (.player opponent .weapon)

private def preachModesty : Option Bool := do
  let card := SEA.SEA_252_R
  let gold := DYN.DYN_243
  let make := Effect.seqL [
    .prim (.createToken .controller gold.id 1),
    .prim (.createCard .controller blue.id (.const 1) .hand) ]
  let brewer := hero "Sea Creation Hero" false
  let brewer := { brewer with front := { brewer.front with abilities :=
    [.activated .instant false {} [] none false { body := make }] } }
  let (s, preacher) ← placeInHand (setup [card, gold, brewer, blue]) payer card
  let (s, activeHero) ← placeCard s payer .hero brewer
  let played ← runActions s (act (.playCard preacher) :: passBoth)
  let deity ← runActions played (act (.activateAbility activeHero 0) :: passBoth)
  let aura ← (deity.zone (.player payer .permanent)).head?
  let (independent, _) ← run deity payer aura [make]
  let (start, _) ← (advance 64 { deity with pending := [.actionPhaseStart payer] } []).toOption
  let upkeep ← resolveSingleTrigger start
  let paid ← runActions upkeep [act (.pickMode 0)]
  let (next, _) ← (advance 64 { paid with pending := [.actionPhaseStart payer] } []).toOption
  let ended ← resolveSingleTrigger next
  let allowed ← runActions ended (act (.activateAbility activeHero 0) :: passBoth)
  return card.wfBool && (deity.obj? aura).any (fun object => object.counterCount (.named "balance") == 1) &&
    (deity.zone (.player payer .hand)).isEmpty && (deity.zone (.player payer .permanent)) == [aura] &&
    (independent.zone (.player payer .hand)).length == 1 && (independent.zone (.player payer .permanent)).length == 2 &&
    (paid.obj? aura).any (fun object => object.counterCount (.named "balance") == 0) &&
    (ended.obj? aura).isNone && (allowed.zone (.player payer .permanent)).length == 1 &&
    (allowed.zone (.player payer .hand)).length == 1

private def anka : Option Bool := do
  let card := SEA.SEA_262_Y
  let watery := SEA.SEA_051_Y
  let (s, source) ← placeCard (setup [card, watery, yellow, blue]) payer .permanent card
  let (s, payment) ← placeInHand s payer watery
  let (s, rejected) ← placeInHand s payer blue
  let (s, _) ← placeCard s payer .deck blue
  let (s, _) ← placeCard s opponent .deck yellow
  let (s, _) ← placeCard s opponent .deck blue
  let choosing ← runActions s [act (.activateAbility source 1)]
  let pay := fun id => act (.pickShuffleCard (some id))
  let enabled ← runActions choosing ([pay payment, act (.pickShuffleCard none)] ++ passBoth)
  let (friendlyDraw, _) ← run enabled payer source [.prim (.draw .controller (.const 1))]
  let (opposingDraw, _) ← run friendlyDraw opponent source [.prim (.draw .controller (.const 2))]
  let (triggered, _) ← (advance 64 { opposingDraw with pending := [.flushTriggers, .priority payer 0] } []).toOption
  let looking ← resolveSingleTrigger triggered
  let discard ← (looking.zone (.player opponent .hand)).head?
  let ended ← runActions looking [act (.pickDiscardCard discard) opponent]
  return card.wfBool && !(legalActions choosing).contains (pay rejected) &&
    (enabled.obj? source).any (·.tapped) && enabled.delayedTriggers.length == 1 &&
    (enabled.zone (.player payer .graveyard)).length == 1 && friendlyDraw.delayedTriggers.length == 1 &&
    friendlyDraw.pendingTriggers.isEmpty && opposingDraw.pendingTriggers.length == 1 &&
    opposingDraw.delayedTriggers.isEmpty && (opposingDraw.zone (.player opponent .hand)).length == 2 &&
    (ended.zone (.player opponent .hand)).length == 1

#guard jackPirate false == some true
#guard jackPirate true == some true
#guard perchedJack true == some true
#guard perchedJack false == some true
#guard preachModesty == some true
#guard anka == some true

end FabTest.SeaRemainingCardEffects
