module

import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.BreakStature

open Fab FabCards FabTest.CruSimulationFixtures
open FabCards.MPG

private def auraAlias : CardDef := {
  id := ⟨"Break Stature aura alias"⟩
  front := { name := "Aura Alias", types := [.token], subtypes := [.aura] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[MPG_014_Y, WTR.WTR_075, auraAlias]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent]
    phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 2, resources := 5 }

private def scenario (nameless : Bool) : Option Bool := do
  let (s, cast) ← placeInHand board payer MPG_014_Y
  let before := createTokens s opponent WTR.WTR_075.id 1
  let [token] := before.zone (.player opponent .permanent) | none
  let op := if nameless then EffectOp.setName "" else .addNames [auraAlias.front.name]
  let configured := { before with activeEffects := [
    { id := 1, source := token, controller := opponent, target := .obj token, op, timestamp := ⟨1⟩ }] }
  let ready ← runActions configured
    (⟨.player payer, .playCard cast⟩ :: passBoth ++ passBoth)
  let hit ← runActions ready (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let resolved ← resolveSingleTrigger hit
  let remainder := resolved.finishTurnEffects
  let opponentTurn := { remainder with active := some opponent, turn := resolved.turn + 1 }
  let expired := opponentTurn.finishTurnEffects
  let creation (state : GameState) (creator receiver : PlayerId) (kind : CardId) :=
    tokenCreationCount state receiver kind 1 (some creator)
  let surviving := if nameless then 1 else 0
  return MPG_014_Y.wfBool && (resolved.locate token).isNone &&
    creation resolved payer opponent WTR.WTR_075.id == 1 &&
    creation resolved opponent payer WTR.WTR_075.id == surviving &&
    creation resolved opponent opponent auraAlias.id == surviving &&
    creation remainder opponent opponent WTR.WTR_075.id == surviving &&
    creation opponentTurn opponent opponent WTR.WTR_075.id == surviving &&
    creation expired opponent opponent WTR.WTR_075.id == 1

#guard [false, true].all fun nameless => scenario nameless == some true

end FabTest.BreakStature
