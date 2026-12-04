module

import FabCards.EVR
import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.MiragingMetamorph

open Fab FabCards FabTest.CruSimulationFixtures

private def miraging := EVR.EVR_139_R
private def aura : CardDef := {
  id := ⟨"Mirage Original"⟩, front := {
    name := "Fixture Original Aura", types := [.action], subtypes := [.aura],
    keywords := [.spectra], entryCounters := [(.steam, 1)] } }
private def secondAura : CardDef := {
  id := ⟨"Mirage Second"⟩, front := {
    name := "Fixture Second Aura", types := [.action], subtypes := [.aura],
    keywords := [.ward 1], entryCounters := [(.steam, 2)],
    abilities := [.triggered .onEnterArena false none none {
      body := .prim (.gainResource .controller (.const 1)) }] } }
private def block : CardDef := {
  id := ⟨"Mirage Defense"⟩, front := {
    name := "Fixture Large Defense", types := [.action], subtypes := [.attack], power := some 6, defense := some 3 } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[miraging, aura, secondAura, block]⟩, active := some payer, turn := 5
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 1 }
private def act (p : PlayerId) (kind : ActionKind) : Action := ⟨.player p, kind⟩

private def destroyedByPhantasm : Option Bool := do
  let (s, original) ← placeCard board payer .permanent aura
  let (s, _) ← placeCard s payer .permanent secondAura
  let (s, rival) ← placeCard s opponent .permanent secondAura
  let s := updateSingleObject s original (fun object => { object with plusPowerCounters := 4, tapped := true })
  let face : ContinuousEffect := {
    id := s.nextTimestamp, source := original, controller := payer, target := .obj original,
    op := .copyFace secondAura.front, timestamp := ⟨s.nextTimestamp⟩ }
  let s := { s with activeEffects := [face], nextTimestamp := s.nextTimestamp + 1 }
  let (s, attack) ← placeInHand s payer miraging
  let (s, defense) ← placeInHand s opponent block
  let fighting ← runActions s (act payer (.playCard attack) :: passBoth ++ passBoth)
  let broken ← runActions fighting ([act opponent (.defendCard defense), act opponent .defendDone] ++ passBoth)
  let [trigger] := broken.pendingTriggers | none
  let pending ← runActions broken [act payer (.pickTriggerStart payer), act payer (.pickTrigger trigger.id)]
  let .chooseModal who _ _ _ options _ :: _ := pending.pending | none
  let choose ← options.findIdx? fun
    | .prim (.transform (.copyPermanentAsToken _ (some id) none)) => id == original
    | _ => false
  let (done, events) ← (step 64 pending (act payer (.pickMode choose))).toOption
  let [created] := (done.zone (.player payer .permanent)).filter (fun id => !(s.zone (.player payer .permanent)).contains id)
    | none
  let entered ← resolveSingleTrigger done
  return miraging.wfBool && who == payer && options.length == 2 && entered.combat.isNone &&
    (entered.poolOf payer).resources == 1 &&
    (done.zone (.player opponent .permanent)).contains rival &&
    (done.obj? created).any (fun obj => obj.kind.phys?.isNone && !obj.tapped &&
      obj.plusPowerCounters == 0 && obj.counterCount .steam == 2) &&
    done.copiableObjectFace? created == some secondAura.front &&
    events.contains (.tokenCreated payer payer secondAura.id) && events.contains (.tokenCopyEnteredArena created)

#guard destroyedByPhantasm == some true

private def fractal (copies : Bool) : Option Bool := do
  let card := OMN.OMN_040_B
  let s := { board with cards := ⟨[card, aura]⟩ }
  let s := s.setPool payer { actionPoints := 1, resources := 3 }
  let (s, _) ← placeCard s payer .permanent aura
  let (s, attack) ← placeInHand s payer card
  let fighting ← runActions s (act payer (.playCard attack) :: passBoth ++ passBoth)
  let hit ← runActions fighting (act opponent .defendDone :: passBoth ++ passBoth)
  let choice ← resolveSingleTrigger hit
  let (done, events) ← (step 64 choice (act payer (.pickMay copies))).toOption
  return card.wfBool && (done.zone (.player payer .permanent)).length == (if copies then 2 else 1) &&
    events.contains (.tokenCreated payer payer aura.id) == copies

#guard fractal true == some true && fractal false == some true

end FabTest.MiragingMetamorph
