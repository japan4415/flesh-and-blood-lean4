module

import FabCards.PEN
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.GloryPlate

open Fab FabCards FabTest.CruSimulationFixtures

private def plate := PEN.PEN_287
private def toughness := SUP.SUP_241
private def attack := WTR.WTR_203_R
private def unrelated := WTR.WTR_075

private def start : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[plate, toughness, attack, unrelated]⟩, active := some payer,
    turn := 6, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def triggerEffect (s : GameState) (id : ObjId) (effects : List Effect) : Option GameState :=
  ((advance 64 { s with pending := .run payer id false [] effects :: s.pending } []).toOption).map Prod.fst

private def checkPlate : Option Bool := do
  let (s, gear) ← placeCard start opponent .chest plate
  let (s, strike) ← placeInHand s payer attack
  let board := createTokens (createTokens (createTokens s payer toughness.id 2)
    opponent toughness.id 1) payer unrelated.id 1
  let [otherAura, own, staying] := board.zone (.player payer .permanent) | none
  let [theirs] := board.zone (.player opponent .permanent) | none
  let departed ← triggerEffect board gear [
    .prim (.destroy (.declared otherAura)), .prim (.destroy (.declared own)), .prim (.banish (.declared theirs) false)]
  let guarding ← runActions departed (⟨.player payer, .playCard strike⟩ :: passBoth ++ passBoth)
  let defended ← runActions guarding [⟨.player opponent, .defendCard gear⟩, ⟨.player opponent, .defendDone⟩]
  let link ← defended.combat.bind CombatChain.activeLink?
  let closed ← runActions defended (passBoth ++ passBoth ++ passBoth ++ passBoth)
  let remaining ← triggerEffect closed gear [.prim (.destroy (.declared staying))]
  let (next, _) ← microStep { remaining with pending := [.endTurnCleanup payer] }
  return plate.wfBool && objEffectiveDefense board gear == some 0 &&
    departed.tokensLeftArenaThisTurn.length == 3 &&
    objEffectiveDefense departed gear == some 2 && linkTotalDefense defended link == 2 &&
    closed.lifeOf opponent == 28 &&
    (closed.obj? gear).any (fun object => object.counterCount .minusOneDefense == 2) &&
    objEffectiveDefense closed gear == some 0 && objEffectiveDefense remaining gear == some 1 &&
    next.tokensLeftArenaThisTurn.isEmpty && clampNonNeg ((objEffectiveDefense next gear).getD 0) == 0

#guard checkPlate == some true

end FabTest.GloryPlate
