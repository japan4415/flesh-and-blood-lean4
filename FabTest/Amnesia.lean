module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.Amnesia

open Fab FabCards FabTest.CruSimulationFixtures

private def defense : CardDef := {
  id := ⟨"Amnesia fixture defense"⟩
  front := {
    name := "Fixture Defense", types := [.defenseReaction], defense := some 2
    cost := some {} } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[OUT.OUT_183_R, defense, WTR.WTR_075]⟩
    active := some payer, turn := 3, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 2 }

private def names (s : GameState) (id : ObjId) : List String :=
  ((s.characteristics id).map (·.allNames)).getD []

private def scenario : Option Bool := do
  let (s, cast) ← placeInHand board payer OUT.OUT_183_R
  let (s, own) ← placeInHand s payer defense
  let (s, holding) ← placeInHand s opponent defense
  let (s, grave) ← placeCard s opponent .graveyard defense
  let (s, token) ← addObject s (.player payer .permanent) {
    kind := .token WTR.WTR_075.id, owner := opponent, controller := payer, timestamp := ⟨0⟩ } .top
  let attacking ← runActions s (⟨.player payer, .playCard cast⟩ :: passBoth ++ passBoth)
  let hit ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let settled ← resolveSingleTrigger hit
  let rename : ContinuousEffect := {
    id := settled.nextTimestamp, source := cast, controller := payer
    target := .obj holding, op := .setName "New Name", timestamp := ⟨settled.nextTimestamp⟩ }
  let renamed := { settled with activeEffects := settled.activeEffects ++ [rename] }
  let rivalTurn := ({ renamed with active := some opponent }).startTurnEffects
  let restored := ({ rivalTurn with active := some payer }).startTurnEffects
  return OUT.OUT_183_R.wfBool && [holding, grave, token].all (fun id => (names settled id).isEmpty) &&
    (settled.objectFace? grave).any (·.names.isEmpty) &&
    (settled.characteristics holding).any (fun chars => chars.types.contains .defenseReaction && chars.defense == some 2) &&
    names settled own == ["Fixture Defense"] && (names rivalTurn holding).isEmpty &&
    names restored holding == ["New Name"] && names restored grave == ["Fixture Defense"] &&
    names restored token == [WTR.WTR_075.front.name]

#guard scenario == some true

end FabTest.Amnesia
