module

import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.ResolvingResourceOfferSimulations

open Fab FabTest.CruSimulationFixtures

private def pitchCard := FabCards.WTR.WTR_205_B
private def might := FabCards.TCC.TCC_105

private def board (cards : List CardDef) (funds : Nat) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨might :: pitchCard :: cards⟩, turn := 5,
      phase := .actionPhase, active := some payer, turnOrder := [payer, opponent],
      pending := [.priority payer 0] }
  ((s.setLife payer 26).setLife opponent 26).setPool payer { actionPoints := 1, resources := funds }

private def prepareAttack (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  let opened ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let [trigger] := opened.pendingTriggers | none
  runActions opened ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def powerOffer (card : CardDef) (spend : Nat) (paid abstain : Int) (accept pitch : Bool) :
    Option Bool := do
  let baseCost := (card.front.cost.getD {}).resources
  let available := if pitch then 0 else spend
  let s := board [card] (baseCost + available)
  let (s, pitchId) ← if pitch then placeInHand s payer pitchCard else some (s, ⟨0⟩)
  let choosing ← prepareAttack s card
  let answer : Action := ⟨.player payer, .pickMay accept⟩
  let chosen ← runActions choosing [answer]
  let settled ← if pitch && accept then runActions chosen [⟨.player payer, .pitchCard pitchId⟩] else some chosen
  let link ← settled.combat.bind CombatChain.activeLink?
  let leftover := available + (if pitch && accept then 3 else 0) - (if accept then spend else 0)
  return (legalActions choosing).contains answer &&
    linkAttackPower settled link == card.front.power.getD 0 + (if accept then paid else abstain) &&
    (settled.poolOf payer).resources == leftover &&
    (settled.zone (.player payer .pitch)).length == (if pitch && accept then 1 else 0)

#guard [FabCards.SUP.SUP_221_R, FabCards.SUP.SUP_222_R, FabCards.SUP.SUP_223_R].all fun card =>
  powerOffer card 1 0 (-1) true false == some true &&
  powerOffer card 1 0 (-1) false false == some true

#guard [(FabCards.SUP.SUP_224_R, 5), (FabCards.SUP.SUP_225_Y, 4), (FabCards.SUP.SUP_226_B, 3)].all fun (card, bonus) =>
  powerOffer card 3 bonus 0 true true == some true && powerOffer card 3 bonus 0 false false == some true

private def varyingAttacker (card : CardDef) (n : Nat) : Option Bool := do
  let baseCost := (card.front.cost.getD {}).resources
  let choosing ← prepareAttack (board [card] (baseCost + 3)) card
  let selected ← runActions choosing [⟨.player payer, .pickMode n⟩]
  let settled ← if n == 0 then some selected else runActions selected [⟨.player payer, .pickMay true⟩]
  return controlledPermanentCount settled payer might.id == n && (settled.poolOf payer).resources == 3 - n

#guard [FabCards.SUP.SUP_098_R, FabCards.SUP.SUP_099_Y, FabCards.SUP.SUP_100_B].all fun card =>
  [0, 1, 2, 3].all fun count => varyingAttacker card count == some true

private def varyingDefender (card : CardDef) : Option Bool := do
  let attack := FabCards.WTR.WTR_203_R
  let token := FabCards.SUP.SUP_241
  let s := (board [card, token, attack] 3).setPool opponent { resources := 3 }
  let (s, id) ← placeInHand s payer attack
  let (s, response) ← placeInHand s opponent card
  let defending ← runActions s (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))
  let ready ← runActions defending [⟨.player opponent, .defendCard response⟩, ⟨.player opponent, .defendDone⟩]
  let [trigger] := ready.pendingTriggers | none
  let settled ← runActions ready ([⟨.player payer, .pickTriggerStart opponent⟩,
    ⟨.player opponent, .pickTrigger trigger.id⟩] ++ passBoth ++
    [⟨.player opponent, .pickMode 2⟩, ⟨.player opponent, .pickMay true⟩])
  return controlledPermanentCount settled opponent token.id == 2 && (settled.poolOf opponent).resources == 1

#guard [FabCards.SUP.SUP_036_R, FabCards.SUP.SUP_037_Y, FabCards.SUP.SUP_038_B].all fun card =>
  varyingDefender card == some true

end FabTest.ResolvingResourceOfferSimulations
