module

import FabCards.PEN
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.SigilDepartures

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef := {
  id := ⟨"Graveyard departure hero"⟩
  front := {
    name := "Graveyard departure hero", types := [.hero], life := some 30
    abilities := [.static_ none .self_ (.playWateryGraveAfterColor .blue)] } }

private def aura : CardDef := {
  id := ⟨"Sigil departure aura"⟩
  front := {
    name := "Sigil of Leaves", types := [.instant], subtypes := [.aura], cost := some {}
    keywords := [.wateryGrave] } }

private def plainAura : CardDef := {
  id := ⟨"Graveyard departure ordinary aura"⟩
  front := { name := "Ordinary Aura", types := [.action], subtypes := [.aura] } }

private def namedToken : CardDef := {
  id := ⟨"Sigil departure token"⟩
  front := { name := "Sigil of Sparks", types := [.token], subtypes := [.aura] } }

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, hero, aura, plainAura, namedToken]⟩, active := some payer
    turn := 4, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def castEffect (s : GameState) (source : ObjId) (effect : Effect) : Option GameState :=
  ((advance 64 { s with pending := .run payer source false [] [effect] :: .flushTriggers :: s.pending } []).toOption).map Prod.fst

private def bindings : Option Bool := do
  let card := ROS.ROS_163
  let (s, gear) ← placeCard (board card) payer .arms card
  let (s, _) ← placeCard s payer .permanent aura
  let (s, _) ← placeCard s payer .permanent plainAura
  let (s, _) ← placeCard s opponent .permanent aura
  let s := createTokens s payer namedToken.id 1
  let ready ← runActions s (act (.activateAbility gear 0) :: passBoth)
  let remove := Effect.prim (.destroyCards .controller (.permanents { subtypes := [.aura] }))
  let fired ← castEffect ready gear remove
  let expired ← castEffect { ready with turn := ready.turn + 1 } gear remove
  let amps (state : GameState) := state.pendingTriggers.countP fun trigger =>
    trigger.source == gear && trigger.effect == .prim (.amp .controller 1)
  return card.wfBool && (ready.locate gear).isNone && amps fired == 2 && amps expired == 0 &&
    (fired.zone (.player opponent .permanent)).length == 1

#guard bindings == some true

private def gravespawning : Option Bool := do
  let card := PEN.PEN_098_B
  let (s, _) ← placeCard (board card) payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  let (s, source) ← placeCard s payer .permanent card
  let (s, cast) ← placeCard s payer .graveyard aura
  let (s, unwanted) ← placeCard s opponent .graveyard plainAura
  let s := { s with colorsEnteredGraveyardThisTurn := [(payer, .blue)] }
  let unrelated ← castEffect s source (.prim (.moveCard (.declared unwanted) .hand .top false))
  let paid ← runActions unrelated [act (.playCard cast)]
  let [trigger] := paid.pendingTriggers | none
  let declaring ← runActions paid [act (.pickTriggerStart payer)]
  let target := act (.pickTrigger trigger.id (some opponent))
  let (stacked, events) ← (step 64 declaring target).toOption
  let [top, _] := stacked.zone .stack | none
  let settled ← runActions stacked passBoth
  return card.wfBool && unrelated.pendingTriggers.isEmpty && trigger.source == source &&
    events.contains (.targetedHero top opponent) && settled.lifeOf opponent == 29

#guard gravespawning == some true

private def silphidae (takeTarget : Bool) : Option Bool := do
  let card := PEN.PEN_099_B
  let (s, target) ← placeCard (board card) opponent .hero hero
  let (s, source) ← placeCard s payer .permanent card
  let (s, eligible) ← placeCard s payer .graveyard card
  let destroyed ← castEffect s source (.prim (.destroy .self_))
  let [trigger] := destroyed.pendingTriggers | none
  let [excluded, _] := destroyed.zone (.player payer .graveyard) | none
  let declaring ← runActions destroyed [act (.pickTriggerStart payer)]
  let select := act (.pickTrigger trigger.id none (if takeTarget then some target else none))
  let stacked ← runActions declaring [select]
  let resolved ← runActions stacked passBoth
  return card.wfBool && trigger.source == source &&
    (if takeTarget then
      let choose (id : ObjId) := act (.pickShuffleCard (some id))
      (legalActions resolved).contains (choose eligible) && !(legalActions resolved).contains (choose excluded) &&
        (runActions resolved [choose eligible, act (.pickShuffleCard none)]).any (fun done =>
          done.lifeOf opponent == 29 && done.locate excluded == some (.player payer .graveyard))
    else
      resolved.lifeOf opponent == 30 && (resolved.zone (.player payer .banished)).isEmpty)

#guard [false, true].all fun takeTarget => silphidae takeTarget == some true

end FabTest.SigilDepartures
