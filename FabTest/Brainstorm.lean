module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.Brainstorm

open Fab FabCards FabTest.CruSimulationFixtures

private def spell := DYN.DYN_196_B

private def hero : CardDef := {
  id := ⟨"Brainstorm fixture hero"⟩
  front := { name := "Fixture Hero", types := [.hero], life := some 20 } }

private def ally : CardDef := {
  id := ⟨"Brainstorm fixture ally"⟩
  front := { name := "Fixture Ally", types := [.action], subtypes := [.ally], life := some 6 } }

private def draw : CardDef := {
  id := ⟨"Brainstorm fixture draw"⟩
  front := {
    name := "Fixture Draw", types := [.instant], cost := some {},
    playEffect := some { body := .prim (.draw .controller (.const 2)) } } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (copies : Nat) : Option Bool := do
  let base : GameState := {
    config := .ccDuel, cards := ⟨[spell, hero, ally, draw]⟩, active := some payer, turn := 3,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((base.setLife payer 20).setLife opponent 20).setPool payer { resources := 3 * copies }
  let (s, self) ← placeCard s payer .hero hero
  let (s, enemy) ← placeCard s opponent .hero hero
  let (s, companion) ← placeCard s opponent .permanent ally
  let (s, packet) ← placeInHand s payer draw
  let (s, _) ← placeCard s payer .deck draw
  let (s, _) ← placeCard s payer .deck draw
  let muting : ContinuousEffect := {
    id := 100, source := ⟨100⟩, controller := opponent, target := .obj self,
    op := .loseAllAbilities, duration := .permanent, timestamp := ⟨0⟩ }
  let prepared ← (List.range copies).foldlM (fun game _ => do
    let (game, instant) ← placeInHand game payer spell
    runActions game (act (.playCard instant) :: passBoth)) { s with activeEffects := [muting] }
  let drawn ← runActions prepared (act (.playCard packet) :: passBoth)
  let offTurn := { prepared with active := some opponent }
  let foreign := compoundDrawTriggers offTurn [.drawn payer ⟨124⟩] false
  let later := compoundDrawTriggers { prepared with phase := .endPhase } [.drawn payer ⟨124⟩] false
  let queued := drawn.pendingTriggers
  let ordering ← runActions drawn [act (.pickTriggerStart payer)]
  let announced ← queued.zipIdx.foldlM (fun state (trigger, index) =>
    let choice := if index % 2 == 0 then enemy else companion
    runActions state [act (.pickTrigger trigger.id none (some choice))]) ordering
  let resolved ← runActions announced (List.replicate queued.length passBoth).flatten
  return spell.wfBool && queued.length == copies * 2 && foreign.length == copies && later.isEmpty &&
    queued.all (·.source == self) && (prepared.characteristics self).any (·.abilitiesLost) &&
    resolved.lifeOf opponent == 20 - Int.ofNat copies &&
    (livingPermanent? resolved companion).any (fun (_, life) => life == 6 - Int.ofNat copies)

#guard scenario 1 == some true
#guard scenario 2 == some true

end FabTest.Brainstorm
