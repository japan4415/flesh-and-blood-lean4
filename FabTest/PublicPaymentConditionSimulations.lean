module

import FabCards.MPW
import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.PublicPaymentConditionSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def sword : CardDef :=
  { id := ⟨"condition-test-sword"⟩
    front := { name := "Fixture sword", types := [.weapon], subtypes := [.sword, .oneHanded], power := some 2 } }

private def fighter : CardDef :=
  { id := ⟨"condition-test-attack"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack],
      power := some 3, defense := some 2, cost := some { actionPoints := 1 } } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨sword :: fighter :: cards⟩,
    phase := .actionPhase, active := some payer, turn := 4, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 28).setLife opponent 28).setPool payer { resources := 7, actionPoints := 2 }

private def downpour (card : CardDef) (sameWeapon : Bool) : Option Bool := do
  let (s, source) ← placeCard (board [card]) payer .weapon sword
  let (s, other) ← placeCard s payer .weapon sword
  let (s, reaction) ← placeInHand s payer card
  let blocked ← runActions s (⟨.player payer, .attackWeapon source⟩ :: (passBoth ++ passBoth))
  let window ← runActions blocked (⟨.player opponent, .defendDone⟩ :: passBoth)
  let link ← window.combat.bind CombatChain.activeLink?
  let liveSource ← link.attackSource
  let sharpened := if sameWeapon then liveSource else other
  let ready := { window with sharpenedThisTurn := [{ player := payer, target := sharpened, wasSword := true }] }
  let settled ← runActions ready (⟨.player payer, .playCard reaction⟩ :: passBoth)
  let strengthened ← settled.combat.bind CombatChain.activeLink?
  return linkAttackPower settled strengthened == 6 &&
    (settled.poolOf payer).resources == 7 - (if sameWeapon then 1 else 2)

#guard [MPW.MPW_086_R, MPW.MPW_087_Y, MPW.MPW_088_B].all fun card =>
  downpour card true == some true && downpour card false == some true

private def volzar : Option Bool := do
  let card := OMN.OMN_096
  let (s, id) ← placeCard (board [card]) payer .weapon card
  let ready := { s with instantsEnteredGraveyardThisTurn := [payer] }
  let unrelated := { s with instantsEnteredGraveyardThisTurn := [opponent] }
  let activation : Action := ⟨.player payer, .activateAbility id 0⟩
  let settled ← runActions ready (activation :: passBoth)
  return !(legalActions s).contains activation && !(legalActions unrelated).contains activation &&
    (legalActions ready).contains activation && (settled.obj? id).any (·.tapped) &&
    settled.activeReplacements.any (fun shield => shield.action == .ampDamage 1) &&
    !(legalActions settled).contains activation

#guard volzar == some true

private def browbeat : Option Bool := do
  let card := OMN.OMN_213_B
  let (s, playId) ← placeInHand (board [card]) payer card
  let (s, first) ← placeInHand s payer fighter
  let (s, _) ← placeInHand s payer fighter
  let attacking ← runActions s (⟨.player payer, .playCard playId⟩ :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let (fewer, _) ← moveObj attacking first (.player payer .graveyard) .top false
  let printed := clampNonNeg (card.front.power.getD 0)
  return linkAttackPower attacking link == printed + 2 &&
    linkAttackPower fewer link == printed + 1

#guard browbeat == some true

end FabTest.PublicPaymentConditionSimulations
