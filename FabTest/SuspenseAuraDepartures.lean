module

import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.SuspenseAuraDepartures

open Fab FabTest.CruSimulationFixtures
open FabCards.SUP

private def hero (name : String) (class_ : ClassType) : CardDef := {
  id := ⟨name⟩
  front := { name, types := [.hero], supertypes := [.class_ class_], life := some 30 } }

private def guardian := hero "Suspense departure Guardian" .guardian
private def brute := hero "Suspense departure Brute" .brute
private def aura : CardDef := {
  id := ⟨"Suspense departure aura fixture"⟩
  front := { name := "Suspense departure aura fixture", types := [.action], subtypes := [.aura] } }

private def board (active : PlayerId) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[SUP_176_B, SUP_177_B, guardian, brute, aura]⟩
    active := some active, turn := 4, turnOrder := [payer, opponent]
    phase := .actionPhase, pending := [.priority active 0] }
  (s.setLife payer 30).setLife opponent 30

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def leave (s : GameState) (source : ObjId) : Option GameState :=
  let effect := Effect.prim (.destroy .self_)
  ((advance 64 { s with pending := .run payer source false [] [effect] :: .flushTriggers :: s.pending } []).toOption).map Prod.fst

private def turnHeads (sameTurn alreadyTapped : Bool) : Option Bool := do
  let active := if sameTurn then opponent else payer
  let (s, keeper) ← placeCard (board active) payer .hero guardian
  let (s, target) ← placeCard s opponent .hero brute
  let (s, source) ← placeCard s payer .permanent SUP_176_B
  let s := updateSingleObject s target (fun object => { object with tapped := alreadyTapped })
  let departed ← leave s source
  let [trigger] := departed.pendingTriggers | none
  let offered ← runActions departed [⟨.player active, .pickTriggerStart payer⟩]
  let aim (id : ObjId) := act (.pickTrigger trigger.id none (some id))
  let ready ← runActions offered [aim target]
  let tapped ← runActions ready (if sameTurn then passBoth.reverse else passBoth)
  let untapped := (execPrim tapped payer source [] (.untapHero (.seated opponent))).1
  let turn := if sameTurn then tapped.turn else tapped.turn + 1
  let current := { tapped with active := some opponent, phase := .endPhase, turn }
  let (finished, _) ← (advance 64 { current with pending := [.endTurnCleanup opponent] } []).toOption
  return SUP_176_B.wfBool && (legalActions offered).contains (aim target) &&
    !(legalActions offered).contains (aim keeper) &&
    (tapped.obj? target).any (·.tapped) && !(untapped.obj? target).any (·.tapped) &&
    current.skipsHeroEndPhaseUntap target && (finished.obj? target).any (·.tapped) &&
    !finished.skipsHeroEndPhaseUntap target

#guard [false, true].all fun sameTurn => [false, true].all fun tapped => turnHeads sameTurn tapped == some true

private def whoBlinks (destroy : Bool) : Option Bool := do
  let (s, _) ← placeCard (board payer) payer .hero guardian
  let (s, _) ← placeCard s opponent .hero brute
  let (s, own) ← placeCard s payer .permanent aura
  let (s, other) ← placeCard s opponent .permanent aura
  let (s, source) ← placeCard s payer .permanent SUP_177_B
  let departed ← leave s source
  let choosing ← resolveSingleTrigger departed
  let .chooseModal _ _ _ _ [.nop, .prim (.destroyCards _ (.destroyAuraOfHeroClass .guardian (some chosen)))] _ :: _ :=
    choosing.pending | none
  let settled ← runActions choosing [act (.pickMode (if destroy then 1 else 0))]
  return SUP_177_B.wfBool && chosen == own && (settled.locate own).isNone == destroy &&
    (settled.locate source).isNone && (settled.locate other).isSome

#guard [false, true].all fun destroy => whoBlinks destroy == some true

end FabTest.SuspenseAuraDepartures
