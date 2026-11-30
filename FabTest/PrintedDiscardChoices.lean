module

import FabCards.SEA
import FabCards.PEN
import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabCards.PEN
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.PrintedDiscardChoices

open Fab FabTest.CruSimulationFixtures

private def gold := FabCards.DYN.DYN_243
private def yellow := FabCards.WTR.WTR_204_Y
private def red := FabCards.WTR.WTR_203_R
private def drawn := FabCards.WTR.WTR_205_B

private def subtypeFixture (name : String) (subtype : Subtype) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], subtypes := [subtype] } }

private def board (card eligible : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, eligible, red, drawn, gold]⟩, active := some payer,
      turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 10, actionPoints := 1 }

private def resolveAttackTrigger (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  let attacking ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let [trigger] ← some attacking.pendingTriggers | none
  runActions attacking ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def used (card spec : CardDef) (reward : GameState → ChainLink → Bool) : Option Bool := do
  let (s, good) ← placeInHand (board card spec) payer spec
  let (s, wrong) ← placeInHand s payer red
  let (s, _) ← placeCard s payer .deck drawn
  let waiting ← resolveAttackTrigger s card
  let decline ← runActions waiting [⟨.player payer, .pickMay false⟩]
  let choose ← runActions waiting [⟨.player payer, .pickMay true⟩]
  let spend : Action := ⟨.player payer, .pickDiscardCard good⟩
  let ineligible : Action := ⟨.player payer, .pickDiscardCard wrong⟩
  let (resolved, events) ← (step 64 choose spend).toOption
  let link ← resolved.combat.bind CombatChain.activeLink?
  let [discard] ← some (resolved.zone (.player payer .graveyard)) | none
  return !(legalFrameActions choose).contains ineligible &&
    declinedKeepsCard decline good && events.contains (.discarded payer discard) &&
    (resolved.cardDefOf? discard).any (·.id == spec.id) && reward resolved link
where
  declinedKeepsCard (s : GameState) (id : ObjId) := (s.zone (.player payer .hand)).contains id

private def rewardGold (s : GameState) (_ : ChainLink) : Bool :=
  controlledPermanentCount s payer gold.id == 1 &&
    (s.zone (.player payer .hand)).any (fun id => (s.cardDefOf? id).any (·.id == drawn.id))

private def noEligible (card : CardDef) : Option Bool := do
  let (s, _) ← placeInHand (board card yellow) payer red
  let resolved ← resolveAttackTrigger s card
  return !(legalFrameActions resolved).any (fun action => match action.kind with | .pickMay _ => true | _ => false) &&
    controlledPermanentCount resolved payer gold.id == 0 && (resolved.zone (.player payer .hand)).length == 1

#guard [FabCards.SEA.SEA_159_R, FabCards.SEA.SEA_160_Y, FabCards.SEA.SEA_161_B,
        FabCards.SEA.SEA_169_R, FabCards.SEA.SEA_170_Y, FabCards.SEA.SEA_171_B].all
  fun card => used card yellow rewardGold == some true && noEligible card == some true

#guard [FabCards.PEN.PEN_159_R, FabCards.PEN.PEN_160_Y, FabCards.PEN.PEN_161_B].all fun card =>
  used card (subtypeFixture "Ally fixture" .ally) (fun s link =>
    linkAttackPower s link == (card.front.power.getD 0).toNat + 1 && linkHasKeyword s link .goAgain) == some true

#guard [FabCards.IAR.IAR_072_R, FabCards.IAR.IAR_073_Y, FabCards.IAR.IAR_074_B].all fun card =>
  used card (subtypeFixture "Zombie fixture" .zombie) (fun s link =>
    linkAttackPower s link == (card.front.power.getD 0).toNat &&
    s.activeEffects.any (fun effect => match effect.target, effect.op with
      | .nextAttack _, .addPower 1 => true
      | _, _ => false)) == some true

end FabTest.PrintedDiscardChoices
