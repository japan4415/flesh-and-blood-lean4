module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoItemActivationSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVO

private def item (name : String) (hasCrank : Bool) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.item], keywords := if hasCrank then [.crank] else [] } }

private def basicItem := item "Item activation fixture" false
private def crankItem := item "Crank item activation fixture" true
private def illusionistAura : CardDef :=
  { id := ⟨"Tidemaw Illusionist fixture"⟩
    front := { name := "Tidemaw Illusionist fixture", supertypes := [.class_ .illusionist]
               types := [.action], subtypes := [.aura] } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 40).setPool payer { actionPoints := 2, resources := 0 }

private def reusable (source : CardDef) (instant : Bool) : Option Bool := do
  let initial := board [source, basicItem, crankItem]
  let (s, top) ← placeCard initial payer .deck basicItem
  let (s, copyInHand) ← placeInHand s payer source
  let (s, sourceId) ← placeCard s payer .permanent source
  let (s, target) ← placeCard s payer .permanent crankItem
  let (s, decoy) ← placeCard s payer .permanent basicItem
  let (s, rival) ← placeCard s opponent .permanent crankItem
  let action : Action := ⟨.player payer, .activateAbility sourceId 0⟩
  let hand : Action := ⟨.player payer, .activateAbility copyInHand 0⟩
  let offTurn := { s with active := some opponent, pending := [.priority payer 0] }
  let (paid, events) ← (step 64 s action).toOption
  let [first, bottom] := paid.zone (.player payer .deck) | none
  let resolved ← runActions paid passBoth
  let final ← if source.id == EVO_077_B.id then
      match resolved.pending with
      | .chooseModal _ _ _ _ [_] :: _ => runActions resolved [⟨.player payer, .pickMode 0⟩]
      | _ => some resolved
    else some resolved
  let steam (id : ObjId) := ((final.obj? id).map (·.counterCount .steam)).getD 0
  return first == top && bottom != sourceId &&
    (paid.cardDefOf? bottom).any (·.id == source.id) && (paid.obj? bottom).any (·.faceDown) &&
    (paid.locate sourceId).isNone && (paid.zone .stack).length == 1 &&
    events.contains (.moved sourceId bottom (.player payer .permanent) (.player payer .deck)) &&
    !(events.contains (.destroyed sourceId)) && !(legalActions s).contains hand &&
    (legalActions offTurn).contains action == instant &&
    (paid.poolOf payer).actionPoints == (if instant then 2 else 1) &&
    (paid.poolOf payer).resources == 0 && paid.lifeOf payer == 30 &&
    (final.poolOf payer).resources == (if source.id == EVO_075_B.id then 1 else 0) &&
    final.lifeOf payer == (if source.id == EVO_076_B.id then 32 else 30) &&
    steam target == (if source.id == EVO_077_B.id then 1 else 0) &&
    steam decoy == 0 && steam rival == 0

#guard reusable EVO_075_B true == some true
#guard reusable EVO_076_B false == some true
#guard reusable EVO_077_B true == some true

private def tidemaw (destroyedPlayer : PlayerId) (illusionist : Bool) : Option Bool := do
  let source := EVO_244_B
  let victim := if illusionist then illusionistAura else basicItem
  let (s, spell) ← placeInHand (board [source, victim]) payer source
  let (s, id) ← placeCard s destroyedPlayer .permanent victim
  let installed ← runActions s (⟨.player payer, .playCard spell⟩ :: passBoth)
  let tidemaw ← (installed.zone (.player payer .permanent)).find? fun id =>
    (installed.cardDefOf? id).any (·.id == source.id)
  let (after, events) := destroyObject installed id
  let triggered := queueRuleEventTriggers after events (before := some installed)
  let ready := { triggered with pending := .flushTriggers :: triggered.pending }
  let expected := destroyedPlayer == payer && illusionist
  let resolved ← if expected then do
      let (choosing, _) ← (advance 64 ready []).toOption
      resolveSingleTrigger choosing
    else some ready
  return triggered.pendingTriggers.length == (if expected then 1 else 0) &&
    ((resolved.obj? tidemaw).map (·.counterCount .plusOnePower)).getD 0 == (if expected then 1 else 0)

#guard [false, true].all fun typed =>
  [payer, opponent].all fun player => tidemaw player typed == some true

end FabTest.EvoItemActivationSimulations
