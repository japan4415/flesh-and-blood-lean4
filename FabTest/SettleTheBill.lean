module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.SettleTheBill

open Fab FabCards FabTest.CruSimulationFixtures

private def bill := OMN.OMN_237_R
private def arrow : CardDef := {
  id := ⟨"Fixture Billing Arrow"⟩, front := {
    name := "Fixture Billing Arrow", types := [.action], subtypes := [.attack, .arrow],
    power := some 4, cost := some { actionPoints := 1 } } }
private def bow : CardDef := {
  id := ⟨"Fixture Billing Bow"⟩, front := {
    name := "Fixture Billing Bow", types := [.weapon], subtypes := [.bow, .twoHanded] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def billOutcome (load : Bool) : Option Bool := do
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[bill, arrow, bow]⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((setup.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 1 }
  let (s, _) ← placeCard s payer .weapon bow
  let (s, action) ← placeInHand s payer bill
  let (s, card) ← placeInHand s payer arrow
  let (s, hidden) ← placeCard s opponent .arsenal arrow
  let ready ← runActions s (act (.playCard action) :: passBoth)
  let after ← runActions ready (if load then
      [act (.pickShuffleCard (some card)), act (.pickShuffleCard none)]
    else [act (.pickShuffleCard none)])
  if !load then
    return after.zone (.player payer .arsenal) == [] && after.activeEffects.isEmpty &&
      (after.poolOf payer).actionPoints == 1
  let [loaded] := after.zone (.player payer .arsenal) | none
  let attacking ← runActions after (act (.playCard loaded) :: passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let hit ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let finished ← resolveSingleTrigger hit
  return bill.wfBool && (after.obj? loaded).any (!·.faceDown) && linkAttackPower attacking link == 7 &&
    hit.lifeOf opponent == 23 && (hit.zone (.player opponent .arsenal)).contains hidden &&
    (finished.zone (.player opponent .arsenal)).isEmpty

#guard billOutcome true == some true
#guard billOutcome false == some true

end FabTest.SettleTheBill
