module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.LoomingDoom

open Fab FabCards FabTest.CruSimulationFixtures

private def doom := CounterKind.named "doom"
private def runechant := ARC.ARC_112

private def hero : CardDef :=
  { id := ⟨"doom-fixture-hero"⟩
    front := { name := "Doom fixture hero", types := [.hero], life := some 20 } }

private def ally : CardDef :=
  { id := ⟨"doom-fixture-ally"⟩
    front := { name := "Doom fixture ally", types := [.action], subtypes := [.ally], life := some 6 } }

private def countedAsRunechant : CardDef :=
  { id := ⟨"doom-fixture-counted-runechant"⟩
    front := { name := "Doom fixture other Runechant", types := [.action], subtypes := [.aura]
               abilities := [.static_ none .self_ .countsAsRunechant] } }

private def board : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[hero, ally, runechant, countedAsRunechant, DYN.DYN_175_B]⟩,
    active := some payer, turn := 4, turnOrder := [payer, opponent],
    phase := .actionPhase, pending := [.priority payer 0] }
  ((state.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 3 }

private def beginEnd (state : GameState) (player : PlayerId) : Option GameState :=
  let next := { state with active := some player, pending := [.endPhaseStart player] }
  ((advance 64 next []).toOption).map Prod.fst

private def resolveAtWithEvents (state : GameState) (target : ObjId) : Option (GameState × List Event) := do
  let [trigger] := state.pendingTriggers | none
  let selected ← runActions state [⟨.player payer, .pickTriggerStart payer⟩]
  (step 64 selected ⟨.player payer, .pickTrigger trigger.id none (some target)⟩).toOption

private def resolveAt (state : GameState) (target : ObjId) : Option GameState :=
  (resolveAtWithEvents state target).map Prod.fst

private def lifecycle : Option Bool := do
  let card := DYN.DYN_175_B
  let (s, hand) ← placeInHand board payer card
  let (s, target) ← placeCard s opponent .hero hero
  let (s, allyId) ← placeCard s opponent .permanent ally
  let (s, substitute) ← placeCard s payer .permanent countedAsRunechant
  let s := createTokens (createTokens s payer runechant.id 1) opponent runechant.id 1
  let entered ← runActions s (⟨.player payer, .playCard hand⟩ :: passBoth)
  let source ← (entered.zone (.player payer .permanent)).find? (fun id => (entered.cardDefOf? id).any (·.id == card.id))
  let armed ← resolveSingleTrigger entered
  let otherTurn ← beginEnd armed opponent
  let first ← beginEnd armed payer
  let afterHero ← resolveAt first target
  let second ← beginEnd afterHero payer
  let (afterAlly, damage) ← resolveAtWithEvents second allyId
  let third ← beginEnd afterAlly payer
  let finished ← resolveAt third target
  let count (s : GameState) := ((s.obj? source).map (·.counterCount doom)).getD 0
  return card.wfBool && (armed.locate substitute).isNone &&
    (controlledRunechants armed payer).isEmpty && (controlledRunechants armed opponent).length == 1 &&
    count armed == 2 && count otherTurn == 2 && otherTurn.pendingTriggers.isEmpty &&
    count afterHero == 1 && afterHero.lifeOf opponent == 18 &&
    count afterAlly == 0 && (afterAlly.locate source).isSome &&
    damage.contains (.damageDealtToLivingCard allyId .arcane 2) &&
    (livingPermanent? afterAlly allyId).any (fun (_, life) => life == 6) &&
    (finished.locate source).isNone && finished.lifeOf opponent == 18

#guard lifecycle == some true

private def lostTarget (removeSource : Bool) : Option Bool := do
  let card := DYN.DYN_175_B
  let (s, source) ← placeCard board payer .permanent card
  let (s, target) ← placeCard s opponent .permanent ally
  let s := updateSingleObject s source (·.addCounterVal doom 1)
  let waiting ← beginEnd s payer
  let [trigger] := waiting.pendingTriggers | none
  let (stacked, _) ← stackPendingTrigger waiting payer trigger none (some target) [] [] [.resolveStack]
  let withoutTarget := (destroyObject stacked target).1
  let ready := if removeSource then (destroyObject withoutTarget source).1 else withoutTarget
  let (finished, events) ← (advance 64 ready []).toOption
  return events.all (fun | .damageDealtToLivingCard .. => false | _ => true) &&
    finished.lifeOf opponent == 20 && (finished.locate source).isNone == removeSource &&
    (finished.obj? source).all (fun object => object.counterCount doom == 0)

#guard [false, true].all fun removeSource => lostTarget removeSource == some true

end FabTest.LoomingDoom
