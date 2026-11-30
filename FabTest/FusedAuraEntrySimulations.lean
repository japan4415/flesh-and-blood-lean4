module

import FabCards.ELE
import FabTest.CruSimulationFixtures
meta import FabCards.ELE
meta import FabTest.CruSimulationFixtures

namespace FabTest.FusedAuraEntrySimulations

open Fab FabTest.CruSimulationFixtures

private def frostbite := FabCards.ELE.ELE_111
private def seismic := FabCards.WTR.WTR_075
private def attack := FabCards.WTR.WTR_203_R

private def material (talent : Talent) : CardDef :=
  { id := ⟨"fused-aura-fixture-card"⟩, front :=
    { name := "Fixture material", supertypes := [.talent talent], types := [.action] } }

private def board (card : CardDef) (talent : Talent) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, material talent, frostbite, seismic, attack]⟩,
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase,
      pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 8 }

private def finishTriggers (state : GameState) (hero : Option PlayerId) : Option GameState := do
  let stack := state.pendingTriggers.map fun trig => Action.mk (.player payer) (.pickTrigger trig.id hero)
  if stack.isEmpty then some state else
    runActions state (⟨.player payer, .pickTriggerStart payer⟩ :: stack ++
      (List.replicate stack.length passBoth).flatten)

private def aura (card : CardDef) (talent : Talent) (pay : Bool) (bonus : Nat) : Option Bool := do
  let (s, choice) ← placeInHand (board card talent) payer (material talent)
  let (s, id) ← placeInHand s payer card
  let paid ← runActions s ([⟨.player payer, .playCard id⟩, ⟨.player payer, .pickMay pay⟩] ++
    if pay then [⟨.player payer, .pickHandCostCard choice⟩] else [])
  let entered ← runActions paid passBoth
  let triggered ← finishTriggers entered (if talent == .ice then some opponent else none)
  let expected := if talent == .ice then frostbite else seismic
  let receiver := if talent == .ice then opponent else payer
  let myAuras := controlledPermanentCount triggered payer card.id
  let tokens := controlledPermanentCount triggered receiver expected.id
  let reset := { triggered with
    turn := triggered.turn + 1
    phase := .startPhase
    pending := [.actionPhaseStart payer] }
  let (starting, _) ← (advance 64 reset []).toOption
  let prepared ← finishTriggers starting none
  let (s, source) ← placeInHand prepared payer attack
  let battling ← runActions s (⟨.player payer, .playCard source⟩ :: passBoth)
  let link ← battling.combat.bind CombatChain.activeLink?
  return myAuras == 1 && tokens == (if pay then 1 else 0) &&
    triggered.pendingTriggers.isEmpty && controlledPermanentCount prepared payer card.id == 0 &&
    linkAttackPower battling link == (attack.front.power.getD 0).toNat + bonus

#guard [(FabCards.ELE.ELE_025_R, 3), (FabCards.ELE.ELE_026_Y, 2), (FabCards.ELE.ELE_027_B, 1)].all
  fun (card, amount) => aura card .ice true amount == some true && aura card .ice false amount == some true
#guard [(FabCards.ELE.ELE_028_R, 3), (FabCards.ELE.ELE_029_Y, 2), (FabCards.ELE.ELE_030_B, 1)].all
  fun (card, amount) => aura card .earth true amount == some true && aura card .earth false amount == some true

end FabTest.FusedAuraEntrySimulations
