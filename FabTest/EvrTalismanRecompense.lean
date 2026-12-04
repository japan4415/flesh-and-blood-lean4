module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrTalismanRecompense

open Fab FabCards FabTest.CruSimulationFixtures

private def talisman := EVR.EVR_191_Y
private def paidAttack : CardDef := {
  id := ⟨"Talisman payment attack"⟩, front := {
    name := "Talisman payment attack", types := [.action], subtypes := [.attack],
    cost := some { resources := 3, actionPoints := 1 }, power := some 2, defense := some 2 } }
private def red := WTR.WTR_206_R
private def yellow := WTR.WTR_207_Y

private def start : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[talisman, paidAttack, red, yellow]⟩, active := some payer,
    turn := 3, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (((state.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 })


private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def paysRealCost : Option Bool := do
  let (s, item) ← placeCard start payer .permanent talisman
  let (s, attack) ← placeInHand s payer paidAttack
  let (s, first) ← placeInHand s payer red
  let (s, second) ← placeInHand s payer red
  let before := potentialResourceEnergy s payer (some attack)
  let after ← runActions s [act (.playCard attack), act (.pitchCard first)]
  return before == 4 && after.locate item == none &&
    (after.zone (.player payer .graveyard)).any (fun id => (after.cardDefOf? id).any (·.id == talisman.id)) &&
    after.itemsDestroyedThisTurn.contains payer && (after.poolOf payer).resources == 0 &&
    after.locate second == some (.player payer .hand) &&
    (after.zone .stack).any (fun id => (after.cardDefOf? id).any (·.id == paidAttack.id))

private def otherYieldDoesNotDestroy : Option Bool := do
  let (s, item) ← placeCard start payer .permanent talisman
  let (s, nonRed) ← placeInHand s payer yellow
  let (s, _) ← placeInHand s payer red
  let (moved, _, events) ← pitchOne s payer nonRed
  return talisman.wfBool && potentialResourceEnergy s payer == 5 &&
    moved.locate item == some (.player payer .permanent) && (moved.poolOf payer).resources == 2 &&
    !(events.contains (.destroyed item))

#guard paysRealCost == some true
#guard otherYieldDoesNotDestroy == some true

end FabTest.EvrTalismanRecompense
