module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.DouseInRuneblood

open Fab FabCards FabTest.CruSimulationFixtures

private def card := HNT.HNT_254_R

private def preparation : CardDef := {
  id := ⟨"Douse in Runeblood fixture action"⟩
  front := {
    name := "Preparation", types := [.action], keywords := [.goAgain],
    cost := some { actionPoints := 1 } } }

private def scenario (plays : Nat) (modifier : Option EffectOp) (created : Nat) : Option Bool := do
  let base : GameState := {
    config := .ccDuel, cards := ⟨[card, preparation, ARC.runechantToken]⟩, active := some payer,
    turn := 3, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0],
    nonAttackActionsThisTurn := [opponent, opponent, opponent] }
  let s := ((base.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 1 }
  let (s, strike) ← placeInHand s payer card
  let prepared ← (List.range plays).foldlM (fun state _ => do
    let (state, next) ← placeInHand state payer preparation
    runActions state (⟨.player payer, .playCard next⟩ :: passBoth)) s
  let effects := modifier.toList.map fun op =>
    ({ id := 51, source := ⟨52⟩, controller := payer, target := .player payer,
       op, duration := .thisTurn, timestamp := ⟨51⟩ } : ContinuousEffect)
  let attacking ← runActions { prepared with activeEffects := effects }
    (⟨.player payer, .playCard strike⟩ :: passBoth)
  let triggered ← resolveSingleTrigger attacking
  let after ← runActions triggered (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth ++ passBoth)
  let link ← after.combat.bind CombatChain.activeLink?
  return card.wfBool && (controlledRunechants after payer).length == created &&
    link.goAgainGranted == (created ≥ 3) && (after.poolOf payer).actionPoints == (if created ≥ 3 then 1 else 0)

#guard scenario 0 none 0 == some true
#guard scenario 2 none 2 == some true
#guard scenario 3 none 3 == some true
#guard scenario 2 (some (.addTokenCreation ARC.runechantToken.id 1)) 3 == some true
#guard scenario 3 (some (.cantCreateAurasWithNames ["Runechant"])) 0 == some true

end FabTest.DouseInRuneblood
