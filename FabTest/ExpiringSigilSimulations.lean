module

import FabCards.ROS
import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.ExpiringSigilSimulations

open Fab FabTest.CruSimulationFixtures

private def cardInDeck := FabCards.WTR.WTR_203_R
private def discard := FabCards.WTR.WTR_206_R
private def earth := FabCards.ELE.ELE_109
private def rune := FabCards.ARC.ARC_112

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, cardInDeck, discard, earth, rune]⟩,
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase,
      pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 8, actionPoints := 1 }

private def putInPlay (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (⟨.player payer, .playCard id⟩ :: passBoth)

private def resolveOne (s : GameState) : Option GameState := do
  let [trig] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trig.id⟩] ++ passBoth)

private def beginNextActionPhase (s : GameState) : Option GameState :=
  let starting := { s with
    pending := [.actionPhaseStart payer]
    turn := s.turn + 1
    phase := .startPhase }
  ((advance 64 starting []).toOption).map Prod.fst

private def ward (card : CardDef) (n : Nat) : Option Bool := do
  let installed ← putInPlay (board card) card
  let (damaged, _) := applyDamageWithPrevention installed payer .physical 5
  let upcoming ← beginNextActionPhase installed
  let expired ← resolveOne upcoming
  return damaged.lifeOf payer == 20 - Int.ofNat (5 - n) &&
    controlledPermanentCount damaged payer card.id == 0 &&
    controlledPermanentCount expired payer card.id == 0 &&
    (expired.zone (.player payer .graveyard)).length == 1 &&
    (damaged.zone (.player payer .graveyard)).length == 1

#guard [(FabCards.UPR.UPR_218_R, 4), (FabCards.UPR.UPR_219_Y, 3), (FabCards.UPR.UPR_220_B, 2)].all
  fun (card, n) => ward card n == some true

private def defeatAura (s : GameState) (card : CardDef) (expire : Bool) : Option GameState := do
  let installed ← putInPlay s card
  if expire then
    let starting ← beginNextActionPhase installed
    resolveOne starting
  else
    let target ← (installed.zone (.player payer .permanent)).head?
    let destroy := Frame.run opponent target false [] [.prim (.destroy (.declared target))]
    let pending := [destroy, .flushTriggers, .priority payer 0]
    ((advance 64 { installed with pending } []).toOption).map Prod.fst

private def tokens (card token : CardDef) (expire : Bool) : Option Bool := do
  let departed ← defeatAura (board card) card expire
  let after ← resolveOne departed
  return controlledPermanentCount after payer card.id == 0 &&
    controlledPermanentCount after payer token.id == 1

#guard [false, true].all fun expire =>
  tokens FabCards.ROS.ROS_070_B earth expire == some true &&
  tokens FabCards.ROS.ROS_161_B rune expire == some true

private def draw (card : CardDef) (mustDiscard : Bool) : Option Bool := do
  let (s, _) ← placeCard (board card) payer .deck cardInDeck
  let (s, held) ← placeInHand s payer discard
  let departed ← defeatAura s card true
  let after ← resolveOne departed
  let hand := after.zone (.player payer .hand)
  return hand.length == (if mustDiscard then 1 else 2) &&
    hand.contains held == !mustDiscard &&
    hand.any (fun id => (after.cardDefOf? id).any (·.id == cardInDeck.id))

#guard draw FabCards.ROS.ROS_022_Y false == some true
#guard draw FabCards.ROS.ROS_226_B true == some true

end FabTest.ExpiringSigilSimulations
