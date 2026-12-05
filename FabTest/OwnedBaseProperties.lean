module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.OwnedBaseProperties

open Fab FabCards FabTest.CruSimulationFixtures

private def blue : CardDef := {
  id := ⟨"Owned base properties fixture"⟩
  front := {
    name := "Owned base properties fixture", types := [.action], subtypes := [.attack]
    color := some .blue, pitch := some 3
    supertypes := [.class_ .warrior, .talent .light], power := some 4, defense := some 3
    cost := some { resources := 0 } } }

private def board (attack : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[attack, blue]⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 4, actionPoints := 1 }

private def resolveHit (s : GameState) (attack : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer attack
  let opened ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth ++ passBoth)
  let hit ← runActions opened (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  resolveSingleTrigger hit

private def throughAffectedTurn (s : GameState) : GameState :=
  ({ s.finishTurnEffects with active := some opponent, turn := s.turn + 1 }).startTurnEffects

private def blanch (attack : CardDef) : Option Bool := do
  let (s, prior) ← placeInHand (board attack) opponent blue
  let (s, priorPitch, _) ← pitchOne s opponent prior
  let (s, newPitch) ← placeInHand s opponent blue
  let (s, deck) ← placeCard s opponent .deck blue
  let (s, own) ← placeInHand s payer blue
  let borrowed : ContinuousEffect := {
    id := 70, source := own, controller := payer, target := .obj deck, op := .setController payer
    duration := .untilEndOfNextTurn, timestamp := ⟨70⟩ }
  let resolved ← resolveHit { s with activeEffects := [borrowed] } attack
  let (pitched, currentPitch, _) ← pitchOne resolved opponent newPitch
  let next := throughAffectedTurn pitched
  let restored := next.finishTurnEffects
  let color (s : GameState) (id : ObjId) := (s.characteristics id).bind (·.color)
  let blueFilter : CardFilter := { color := some .blue }
  return attack.wfBool && color resolved priorPitch == none &&
    (resolved.objectFace? deck).any (·.color.isNone) &&
    (resolved.cardDefOf? deck).any (·.front.color.isNone) &&
    (resolved.characteristics deck).any (·.controller == payer) && color resolved own == some .blue &&
    pitched.pitchedMatchingCountThisTurn opponent blueFilter == 1 &&
    (pitched.poolOf opponent).resources == 6 && color next currentPitch == none &&
    color restored deck == some .blue && color restored currentPitch == some .blue

#guard [MST.MST_194_R, MST.MST_195_Y, MST.MST_196_B].all fun card => blanch card == some true

private def eraseFace : Option Bool := do
  let card := UPR.UPR_187_R
  let (s, inHand) ← placeInHand (board card) opponent blue
  let (s, gifted) ← placeCard s opponent .graveyard blue
  let (s, own) ← placeCard s payer .deck blue
  let (s, token) ← addObject s (.player opponent .permanent) {
    kind := .token blue.id, owner := opponent, controller := opponent, timestamp := ⟨0⟩ } .top
  let grant : ContinuousEffect := {
    id := 70, source := own, controller := payer, target := .obj gifted, op := .addSupertype (.talent .shadow)
    duration := .untilEndOfNextTurn, timestamp := ⟨70⟩ }
  let resolved ← resolveHit { s with activeEffects := [grant] } card
  let next := throughAffectedTurn resolved
  let types (s : GameState) (id : ObjId) := (s.characteristics id).map (·.supertypes)
  return card.wfBool && (resolved.objectFace? inHand).any (·.supertypes.isEmpty) &&
    (resolved.cardDefOf? inHand).any (·.front.supertypes.isEmpty) && types resolved inHand == some [] &&
    types resolved gifted == some [.talent .shadow] && types resolved token == some blue.front.supertypes &&
    types resolved own == some blue.front.supertypes && types next inHand == some [] &&
    types next.finishTurnEffects inHand == some blue.front.supertypes

#guard eraseFace == some true

end FabTest.OwnedBaseProperties
