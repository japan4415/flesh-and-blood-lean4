module

import FabCards.IAR
import FabCards.DTD
import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabCards.DTD
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.ChargeCostSimulations

open Fab FabTest.CruSimulationFixtures

private def red := FabCards.WTR.WTR_203_R
private def yellow := FabCards.WTR.WTR_204_Y
private def courage := FabCards.DTD.DTD_232
private def flurry := FabCards.MPW.MPW_135
private def quicken := FabCards.WTR.WTR_225
private def spellbane := FabCards.DYN.DYN_246

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[red, yellow, courage, flurry, quicken, spellbane] ++ cards⟩, active := some payer,
      turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 25).setLife opponent 25).setPool payer { resources := 7, actionPoints := 1 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def beginCharge (card : CardDef) (payment : CardDef) : Option (GameState × GameState × ObjId) := do
  let (s, handCard) ← placeInHand (board [card, payment]) payer payment
  let (ready, attack) ← placeInHand s payer card
  let announced ← runActions ready [play attack]
  return (ready, announced, handCard)

private def chooseCost (announced : GameState) (selected : ObjId) : Option (GameState × List Event) := do
  let decided ← runActions announced [⟨.player payer, .pickMay true⟩]
  let .chooseHandCardCost player _ _ _ .charge :: _ := decided.pending | none
  if player != payer then none else
    (step 64 decided ⟨.player payer, .pickHandCostCard selected⟩).toOption

private def paysOptional (card : CardDef) : Option Bool := do
  let (initial, announced, handCard) ← beginCharge card red
  let accepted ← runActions announced [⟨.player payer, .pickMay true⟩]
  let cancelled ← runActions accepted [⟨.player payer, .cancelPlay⟩]
  let (paid, events) ← chooseCost announced handCard
  let declined ← runActions announced [⟨.player payer, .pickMay false⟩]
  let [added] ← some (paid.zone (.player payer .soul)) | none
  let [layer] ← some (paid.zone .stack) | none
  let charge := (paid.layerMeta.get? layer.n).bind (·.chargedColor)
  return events.contains (.charged payer added) && paid.chargedThisTurn.contains payer && charge == some .red &&
    (paid.cardDefOf? added).any (·.id == red.id) && (paid.locate handCard).isNone &&
    cancelled.zone (.player payer .hand) == initial.zone (.player payer .hand) &&
    (cancelled.zone .stack).isEmpty && cancelled.poolOf payer == initial.poolOf payer &&
    (declined.zone (.player payer .soul)).isEmpty && !declined.chargedThisTurn.contains payer &&
    declined.locate handCard == some (.player payer .hand)

#guard [FabCards.MON.MON_045_R, FabCards.MON.MON_046_Y, FabCards.MON.MON_047_B,
  FabCards.MON.MON_051_R, FabCards.MON.MON_052_Y, FabCards.MON.MON_053_B].all
  fun card => paysOptional card == some true

private def resolveSingleTrigger (s : GameState) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def afterAttack (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def combatCharge (card : CardDef) (reward : Nat) (withCharge : Bool) (withYellow : Bool) : Option Bool := do
  let payment := if withYellow then yellow else red
  let (s, _) ← placeCard (board [card]) payer .deck red
  let (s, handCard) ← placeInHand s payer payment
  let (ready, attack) ← placeInHand s payer card
  let announced ← runActions ready [play attack]
  let paid ← if withCharge then (chooseCost announced handCard).map Prod.fst
    else runActions announced [⟨.player payer, .pickMay false⟩]
  let opened ← runActions paid (passBoth ++ passBoth)
  let link ← opened.combat.bind CombatChain.activeLink?
  let dealt ← afterAttack opened
  let matchesColor := withYellow && withCharge
  let shouldTrigger := (withCharge && (reward == 1 || reward == 2 || reward == 7)) ||
    (matchesColor && reward == 6)
  let resolved ← if shouldTrigger then resolveSingleTrigger dealt else some dealt
  let finished ← runActions resolved passBoth
  let powers := (card.front.power.getD 0).toNat + if matchesColor && reward == 4 then 1 else 0
  let goes := (withCharge && (reward == 3 || reward == 7)) || (matchesColor && reward == 6)
  let expectedColor := if withCharge then payment.front.color else none
  let movedToSoul := withCharge && reward == 2
  return linkAttackPower opened link == powers && link.chargedColor == expectedColor &&
    linkHasKeyword opened link .overpower == (matchesColor && reward == 5) &&
    dealt.pendingTriggers.length == (if shouldTrigger then 1 else 0) &&
    (finished.zone (.player payer .hand)).length == (if withCharge then if reward == 1 then 1 else 0 else 1) &&
    (finished.zone (.player payer .soul)).length == (if withCharge then if movedToSoul then 2 else 1 else 0) &&
    (finished.poolOf payer).actionPoints == (if goes then 1 else 0) &&
    controlledPermanentCount finished payer courage.id == (if withCharge && reward == 7 then 1 else 0)

#guard [
  ([FabCards.MON.MON_042_R, FabCards.MON.MON_043_Y, FabCards.MON.MON_044_B], 1),
  ([FabCards.MON.MON_048_R, FabCards.MON.MON_049_Y, FabCards.MON.MON_050_B], 2),
  ([FabCards.MON.MON_054_R, FabCards.MON.MON_055_Y, FabCards.MON.MON_056_B], 3),
  ([FabCards.DTD.DTD_057_R, FabCards.DTD.DTD_058_Y, FabCards.DTD.DTD_059_B], 4),
  ([FabCards.DTD.DTD_063_R, FabCards.DTD.DTD_064_Y, FabCards.DTD.DTD_065_B], 5),
  ([FabCards.DTD.DTD_066_R, FabCards.DTD.DTD_067_Y, FabCards.DTD.DTD_068_B], 6),
  ([FabCards.IAR.IAR_254_R], 7)].all fun (cards, reward) => cards.all fun card =>
    combatCharge card reward true true == some true && combatCharge card reward true false == some true &&
    combatCharge card reward false true == some true

private def solflare (card : CardDef) (token : CardId) (usedCharge : Bool) : Option Bool := do
  let (initial, announced, handCard) ← beginCharge FabCards.MON.MON_045_R card
  if usedCharge then
    let (paid, events) ← chooseCost announced handCard
    let [source] ← some (paid.zone (.player payer .soul)) | none
    let resolved ← resolveSingleTrigger paid
    return events.contains (.charged payer source) && controlledPermanentCount resolved payer token == 1
  else
    let (moved, events) ← (advance 64 { initial with pending := [
      .run payer ⟨0⟩ false [] [.prim (.moveCard (.declared handCard) .soul .bottom false)] ] } []).toOption
    return moved.pendingTriggers.isEmpty && !moved.chargedThisTurn.contains payer &&
      !events.any (fun event => match event with | .charged _ _ => true | _ => false) &&
      controlledPermanentCount moved payer token == 0 && (moved.zone (.player payer .soul)).length == 1

#guard [(FabCards.DTD.DTD_048_Y, courage.id), (FabCards.DTD.DTD_049_Y, quicken.id),
  (FabCards.DTD.DTD_050_Y, spellbane.id), (FabCards.IAR.IAR_253_Y, flurry.id)].all fun (card, token) =>
    solflare card token true == some true && solflare card token false == some true

end FabTest.ChargeCostSimulations
