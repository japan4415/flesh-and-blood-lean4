module

import FabCards.EVR
import FabCards.MON
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.MON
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

private def pickSource (id : ObjId) : Action := act (.pickReplacement (some id.n))

private def selectsOneTalisman (cancel : Bool) : Option Bool := do
  let (s, first) ← placeCard start payer .permanent talisman
  let (s, second) ← placeCard s payer .permanent talisman
  let (s, attack) ← placeInHand s payer paidAttack
  let (s, payment) ← placeInHand s payer red
  let waiting ← runActions s [act (.playCard attack), act (.pitchCard payment)]
  let choices := legalActions waiting
  let done ← runActions waiting [if cancel then act .cancelPlay else pickSource first]
  return choices.contains (pickSource first) && choices.contains (pickSource second) &&
    choices.contains (act .cancelPlay) &&
    !(choices.contains (act (.pickReplacement none))) &&
    !(choices.contains ⟨.player opponent, .pickReplacement (some first.n)⟩) &&
    waiting.locate payment == some (.player payer .hand) &&
    (done.locate first).isSome == cancel && (done.locate second).isSome &&
    (done.locate payment).isSome == cancel &&
    (done.zone .stack).isEmpty == cancel

private def vestigeOrder (talismanFirst : Bool) : Option Bool := do
  let vestige := MON.MON_060
  let pitch := { red with front := { red.front with supertypes := [.talent .light] } }
  let attack := { paidAttack with front := { paidAttack.front with
    cost := some { resources := 2, actionPoints := 1 } } }
  let s := { start with cards := ⟨[talisman, vestige, pitch, attack]⟩, cardsEnteredSoulThisTurn := [payer] }
  let (s, trinket) ← placeCard s payer .permanent talisman
  let (s, armor) ← placeCard s payer .chest vestige
  let (s, swing) ← placeInHand s payer attack
  let (s, payment) ← placeInHand s payer pitch
  let waiting ← runActions s [act (.playCard swing), act (.pitchCard payment)]
  let choices := legalActions waiting
  let done ← runActions waiting [pickSource (if talismanFirst then trinket else armor)]
  return potentialResourceEnergy s payer (some swing) == 4 &&
    choices.contains (pickSource trinket) && choices.contains (pickSource armor) &&
    (done.locate trinket).isNone == talismanFirst &&
    (done.poolOf payer).resources == (if talismanFirst then 2 else 0)


private def pitchAsEffect (fromDeck : Bool) : Option Bool := do
  let (s, first) ← placeCard start payer .permanent talisman
  let (s, second) ← placeCard s payer .permanent talisman
  let origin := if fromDeck then ZoneKind.deck else .hand
  let (s, card) ← placeCard s payer origin red
  let instruction := if fromDeck then
    Effect.prim (.lookAtDeckTop .controller (.pitchTop .any (.crowd .cheer)))
    else .pitchTopOfHand .controller .any (.prim (.gainLife .controller (.const 2)))
  let resolving := { s with
    pending := .run payer first false [] [instruction] :: s.pending }
  let (waiting, _) ← (advance 64 resolving []).toOption
  let choices := legalActions waiting
  let (done, events) ← (step 64 waiting (pickSource second)).toOption
  let reward := if fromDeck then events.contains (.crowdResponded payer .cheer)
    else done.lifeOf payer == 22
  return choices.contains (pickSource first) && choices.contains (pickSource second) &&
    !(choices.contains (act .cancelPlay)) && !(choices.contains (act (.pickReplacement none))) &&
    waiting.locate card == some (.player payer origin) && done.locate second == none &&
    done.locate first == some (.player payer .permanent) && (done.poolOf payer).resources == 3 &&
    (done.zone (.player payer .pitch)).length == 1 && reward

private def pitchesBothTomeCards : Option Bool := do
  let (s, first) ← placeCard start payer .permanent talisman
  let (s, second) ← placeCard s payer .permanent talisman
  let (s, red1) ← placeInHand s payer red
  let (s, red2) ← placeInHand s payer red
  let instruction := Effect.prim (.banishedCardEffect
    (.pitchOrBanishHand { color := some .red } 2 (.pitch [red1, red2])))
  let resolving := { s with pending := .run payer first false [] [instruction] :: s.pending }
  let (waiting, _) ← (advance 64 resolving []).toOption
  let done ← runActions waiting [pickSource first]
  return (legalActions waiting).contains (pickSource second) &&
    done.locate first == none && done.locate second == none &&
    (done.poolOf payer).resources == 6 && (done.zone (.player payer .pitch)).length == 2

#guard pitchAsEffect false == some true
#guard pitchAsEffect true == some true
#guard pitchesBothTomeCards == some true

#guard selectsOneTalisman false == some true
#guard selectsOneTalisman true == some true
#guard vestigeOrder false == some true
#guard vestigeOrder true == some true

#guard paysRealCost == some true
#guard otherYieldDoesNotDestroy == some true

end FabTest.EvrTalismanRecompense
