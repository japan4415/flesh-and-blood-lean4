module

import FabCards.HVY
import FabCards.OMN
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.OMN
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.PublicTurnHistorySimulations

open Fab FabTest.CruSimulationFixtures

private def tome := FabCards.WTR.WTR_160_Y
private def instant := FabCards.ROS.ROS_223_R
private def filler := FabCards.WTR.WTR_203_R
private def defender := FabCards.WTR.WTR_001

private def arena (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, active := some payer
      turn := 4, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { resources := 10, actionPoints := 3 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private inductive DrawCase where
  | none | empty | drawn | movedToHand
  deriving BEq

private def rising (card : CardDef) (choice : DrawCase) (powerBonus : Nat) (goAgain : Bool)
    (discount : Nat) : Option Bool := do
  let (s, booking) ← placeInHand (arena [card, tome, filler]) payer tome
  let (s, source) ← placeInHand s payer card
  let ready ← match choice with
    | .none => some s
    | .empty => runActions s (play booking :: passBoth)
    | .drawn => do
      let (deck, _) ← placeCard s payer .deck filler
      runActions deck (play booking :: passBoth)
    | .movedToHand => do
      let (deck, id) ← placeCard s payer .deck filler
      (moveRuleObj deck id (.player payer .hand)).map Prod.fst
  let drawn := choice == .drawn
  let resolution ← runActions ready (play source :: passBoth)
  let link ← resolution.combat.bind CombatChain.activeLink?
  return ready.drewCardThisTurn.contains payer == drawn &&
    linkAttackPower resolution link == (card.front.power.getD 0).toNat + (if drawn then powerBonus else 0) &&
    (linkHasKeyword resolution link .goAgain) == (drawn && goAgain) &&
    (resolution.poolOf payer).resources + (2 - if drawn then discount else 0) == (ready.poolOf payer).resources

private def allDrawCases (card : CardDef) (power : Nat) (goAgain : Bool) (discount : Nat) : Bool :=
  ([.none, .empty, .drawn, .movedToHand] : List DrawCase).all fun choice =>
    rising card choice power goAgain discount == some true

#guard [FabCards.HVY.HVY_146_R, FabCards.HVY.HVY_147_Y, FabCards.HVY.HVY_148_B].all fun card =>
  allDrawCases card 1 false 0
#guard [FabCards.HVY.HVY_166_R, FabCards.HVY.HVY_167_Y, FabCards.HVY.HVY_168_B].all fun card =>
  allDrawCases card 0 true 0
#guard [FabCards.HVY.HVY_183_R, FabCards.HVY.HVY_184_Y, FabCards.HVY.HVY_185_B].all fun card =>
  allDrawCases card 0 false 1

private def living : CardDef :=
  { id := ⟨"history-fixture-ally"⟩
    front := { name := "Living history fixture", types := [.action], subtypes := [.ally], life := some 10 } }

private inductive GraveCase where
  | existing | opponentEntered | entered | enteredAndLeft
  deriving BEq

private def starfall (spell : CardDef) (normal bonus : Nat) (choice : GraveCase) (aimAtAlly : Bool) :
    Option Bool := do
  let (s, hero) ← placeCard (arena [spell, instant, defender, living]) opponent .hero defender
  let (s, ally) ← placeCard s opponent .permanent living
  let (s, source) ← placeInHand s payer spell
  let ready ← match choice with
    | .existing => (placeCard s payer .graveyard instant).map Prod.fst
    | .opponentEntered => do
      let (before, id) ← placeInHand s opponent instant
      (moveRuleObj before id (.player opponent .graveyard)).map Prod.fst
    | .entered | .enteredAndLeft => do
      let (before, id) ← placeInHand s payer instant
      let after ← runActions before (play id :: passBoth)
      if choice == .enteredAndLeft then
        let [grave] ← some (after.zone (.player payer .graveyard)) | none
        (moveRuleObj after grave (.player payer .banished)).map Prod.fst
      else some after
  let active := choice == .entered || choice == .enteredAndLeft
  let amount := normal + (if active then bonus else 0)
  let target := if aimAtAlly then ally else hero
  let settled ← runActions ready ([play source, ⟨.player payer, .pickObjectTarget target⟩] ++ passBoth)
  let damageMatches := if aimAtAlly then
    (settled.obj? ally).bind (·.life) == some (10 - Int.ofNat amount) && settled.lifeOf opponent == 24
    else settled.lifeOf opponent == 24 - Int.ofNat amount
  return ready.instantsEnteredGraveyardThisTurn.contains payer == active && damageMatches

#guard [(FabCards.OMN.OMN_109_R, 3, 1), (FabCards.OMN.OMN_110_Y, 2, 1), (FabCards.OMN.OMN_111_B, 1, 1),
  (FabCards.OMN.OMN_118_R, 3, 2), (FabCards.OMN.OMN_119_Y, 2, 2), (FabCards.OMN.OMN_120_B, 1, 2)].all
  fun (card, base, bonus) => ([.existing, .opponentEntered, .entered, .enteredAndLeft] : List GraveCase).all
    fun choice => [false, true].all fun ally => starfall card base bonus choice ally == some true

end FabTest.PublicTurnHistorySimulations
