module

import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.NoTallTales

open Fab FabCards FabTest.CruSimulationFixtures

private def followUp : CardDef := {
  id := ⟨"No Tall Tales follow-up fixture"⟩
  front := {
    name := "No Tall Tales follow-up fixture", types := [.action], keywords := [.goAgain]
    cost := some { actionPoints := 1 } } }

private def board (bonus : Int) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[SUP.SUP_170_Y, followUp]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0]
    activeEffects := [{
      id := 1, source := ⟨100⟩, controller := payer, target := .nextAttack .any
      op := .addPower bonus, duration := .thisTurn, timestamp := ⟨1⟩ }] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def scenario (bonus : Int) : Option Bool := do
  let (s, cast) ← placeInHand (board bonus) payer SUP.SUP_170_Y
  let (s, owned) ← placeInHand s opponent followUp
  let (s, foreign) ← placeInHand s opponent followUp
  let s := updateSingleObject s foreign fun obj => { obj with owner := payer }
  let defending ← runActions s (⟨.player payer, .playCard cast⟩ :: passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let tower := bonus >= 9
  let waiting ← if tower then resolveSingleTrigger hit else some hit
  let next := { waiting with
    active := some opponent, turn := 5, phase := .actionPhase, combat := none
    pending := [.priority opponent 0] }
  let restricted := (next.startActionPhaseEffects opponent).setPool opponent { actionPoints := 1 }
  let whenOwned ← runActions restricted (⟨.player opponent, .playCard owned⟩ :: passBoth.reverse)
  let whenForeign ← runActions restricted (⟨.player opponent, .playCard foreign⟩ :: passBoth.reverse)
  let printedGoAgain (state : GameState) (id : ObjId) :=
    (state.characteristics id).any (·.keywords.contains .goAgain)
  return SUP.SUP_170_Y.wfBool && linkAttackPower defending link == (3 + bonus + (if bonus > 0 then 1 else 0)).toNat &&
    hit.pendingTriggers.length == (if tower then 1 else 0) &&
    printedGoAgain waiting owned && printedGoAgain restricted owned == !tower &&
    printedGoAgain restricted foreign && printedGoAgain (restricted.expireEffects .thisActionPhase) owned &&
    (whenOwned.poolOf opponent).actionPoints == (if tower then 0 else 1) &&
    (whenForeign.poolOf opponent).actionPoints == 1

#guard [0, 8, 9, 12].all fun bonus => scenario bonus == some true

end FabTest.NoTallTales
