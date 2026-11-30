module

import FabCards.ARC
import FabCards.DYN
import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.ARC
meta import FabCards.DYN
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.HyperDriverConditions

open Fab FabTest.CruSimulationFixtures

private def physical := FabCards.ARC.ARC_036_R
private def token := FabCards.EVO.Meta.EVO_234_meta
private def filler := FabCards.WTR.WTR_205_B

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, physical, token, filler]⟩, active := some payer,
      turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 10, actionPoints := 1 }

private def paid (s : GameState) (card : CardDef) : Option GameState := do
  let (s, _) ← placeCard s payer .deck filler
  let (s, id) ← placeInHand s payer card
  runActions s [⟨.player payer, .playCard id⟩, ⟨.player payer, .pickMay false⟩]

private def discount (card : CardDef) : Option Bool := do
  let (noneOwn, _) ← placeCard (board card) opponent .permanent physical
  let (hidden, id) ← placeCard noneOwn payer .permanent physical
  let hidden := updateSingleObject hidden id (fun obj => { obj with faceDown := true })
  let one := createTokens noneOwn payer token.id 1
  let (two, _) ← placeCard one payer .permanent physical
  let printed := (card.front.cost.map (·.resources)).getD 0
  let noPay ← paid noneOwn card
  let hiddenPay ← paid hidden card
  let onePay ← paid one card
  let twoPay ← paid two card
  return (noPay.poolOf payer).resources == 10 - printed &&
    (hiddenPay.poolOf payer).resources == 10 - printed &&
    (onePay.poolOf payer).resources == 10 - (printed - 1) &&
    (twoPay.poolOf payer).resources == 10 - (printed - 1)

#guard [FabCards.DYN.DYN_104_R, FabCards.DYN.DYN_105_Y, FabCards.DYN.DYN_106_B,
        FabCards.EVO.EVO_183_R, FabCards.EVO.EVO_184_Y, FabCards.EVO.EVO_185_B].all
  fun card => discount card == some true

private def overpower (card : CardDef) : Option Bool := do
  let (s, driver) ← placeCard (board card) payer .permanent physical
  let ready ← paid s card
  let attack ← runActions ready passBoth
  let link ← attack.combat.bind CombatChain.activeLink?
  let removed := (destroyManyObjs attack [driver]).1
  return linkHasKeyword attack link .overpower && !linkHasKeyword removed link .overpower

#guard [FabCards.EVO.EVO_147_R, FabCards.EVO.EVO_148_Y, FabCards.EVO.EVO_149_B].all
  fun card => overpower card == some true

end FabTest.HyperDriverConditions
