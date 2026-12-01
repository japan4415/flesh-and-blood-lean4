module

import FabCards.ELE
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.ELE
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.TargetedPaymentsAndTurnTaxSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def response : CardDef :=
  { id := ⟨"Target payment fixture"⟩
    front := { name := "Target payment fixture", types := [.instant], cost := some {} } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨response :: cards⟩,
    turn := 5, active := some payer, turnOrder := [payer, opponent], phase := .actionPhase,
    pending := [.priority payer 0] }
  (((s.setLife payer 24).setLife opponent 24).setPool payer { resources := 10, actionPoints := 3 })
    |>.setPool opponent { resources := 5 }

private def winter (card : CardDef) (victim : PlayerId) (cost : Nat) (pays : Bool) : Option Bool := do
  let other := if victim == payer then opponent else payer
  let (s, id) ← placeInHand (board [card]) payer card
  let (s, discard) ← placeInHand s victim response
  let (s, keep) ← placeInHand s victim response
  let (s, spare) ← placeInHand s other response
  let (declared, events) ← (step 64 s ⟨.player payer, .playCard id⟩).toOption
  let (paid, targetEvents) ← (step 64 declared ⟨.player payer, .pickHeroTarget victim⟩).toOption
  let resolves ← runActions paid passBoth
  let resources := (resolves.poolOf victim).resources
  let selected ← runActions resolves [⟨.player victim, .pickMay pays⟩]
  let settled ← if pays then some selected else
      runActions selected [⟨.player victim, .pickDiscardCard discard⟩]
  let alreadyTargeted := events.any (fun | .targetedHero _ _ => true | _ => false)
  return !alreadyTargeted && targetEvents.any (fun
    | .targetedHero _ recipient => recipient == victim
    | _ => false) &&
    (settled.poolOf victim).resources == resources - (if pays then cost else 0) &&
    (settled.locate discard).isSome == pays && settled.locate spare == some (.player other .hand) &&
    settled.locate keep == some (.player victim .hand)

#guard [(ELE.ELE_169_R, 3), (ELE.ELE_170_Y, 2), (ELE.ELE_171_B, 1)].all fun (card, amount) =>
  winter card payer amount true == some true && winter card opponent amount true == some true &&
  winter card payer amount false == some true && winter card opponent amount false == some true

private def tax (card : CardDef) : Option Bool := do
  let (s, id) ← placeInHand (board [card]) payer card
  let (s, next) ← placeInHand s opponent response
  let opened ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let [trig] := opened.pendingTriggers | none
  let taxed ← runActions opened ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trig.id⟩] ++ passBoth)
  let paid ← runActions taxed [⟨.player payer, .pass⟩, ⟨.player opponent, .playCard next⟩]
  return (modifiedCardPlayCost taxed payer response).resources == 1 &&
    (modifiedCardPlayCost taxed opponent response).resources == 1 &&
    paymentResourceSurcharge taxed payer == 0 && paymentResourceSurcharge taxed opponent == 0 &&
    (paid.poolOf opponent).resources == 4 &&
    (modifiedCardPlayCost taxed.finishTurnEffects opponent response).resources == 0

#guard [PEN.PEN_282_R, PEN.PEN_283_Y, PEN.PEN_284_B].all fun card => tax card == some true

end FabTest.TargetedPaymentsAndTurnTaxSimulations
