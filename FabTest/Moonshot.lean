module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.Moonshot

open Fab FabCards FabTest.CruSimulationFixtures

private def moonshot := EVO.EVO_140_Y
private def driver := ARC.ARC_036_R
private def token := EVO.EVO_234

private def other : CardDef := {
  id := ⟨"Moonshot test item"⟩,
  front := { name := "Test Item", types := [.action], subtypes := [.item] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def x (count : Nat) : Action := act (.pickVariableResources (some count))
private def select (id : ObjId) : Action := act (.pickObjectTarget id)

private def scenario (count : Nat) : Option Bool := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[moonshot, driver, token, other]⟩,
    turn := 4, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 10 }
  let (s, opponentDriver) ← placeCard s opponent .permanent driver
  let (s, spare) ← placeCard s payer .permanent other
  let (s, first) ← placeCard s payer .permanent driver
  let (s, second) ← placeCard s payer .permanent driver
  let (s, tokenId) ← addObject s (.player payer .permanent) (enteringToken s payer token.id false)
  let (s, attack) ← placeInHand s payer moonshot
  let play := act (.playCard attack)
  let unboosted := !(legalActions s).contains play
  let announcing ← runActions { s with boostsThisTurn := [payer] } [play]
  let choosing ← runActions announcing [x count]
  let paid ← runActions choosing (([first, second, tokenId].take count).map select)
  let triggered ← runActions paid passBoth
  let settled ← resolveSingleTrigger triggered
  let link ← settled.combat.bind CombatChain.activeLink?
  let more := { link with powerBonus := link.powerBonus + 1 }
  let less := { link with powerBonus := link.powerBonus - 3 }
  return moonshot.wfBool && unboosted && !(legalActions announcing).contains (x 4) &&
    !(legalActions choosing).contains (select spare) &&
    !(legalActions choosing).contains (select opponentDriver) &&
    (settled.poolOf payer).resources == 10 - 2 * count &&
    (settled.zone (.player payer .permanent)).length == 4 - count &&
    (settled.zone (.player payer .graveyard)).length == min 2 count &&
    link.declaredX == count && linkAttackPower settled link == 3 + 3 * count &&
    linkHasKeyword settled link .overpower == (count == 3) &&
    (count != 2 || linkHasKeyword settled more .overpower) &&
    !linkHasKeyword settled less .overpower

#guard scenario 0 == some true
#guard scenario 2 == some true
#guard scenario 3 == some true

end FabTest.Moonshot
