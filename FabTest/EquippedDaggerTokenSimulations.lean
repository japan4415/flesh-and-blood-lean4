module

import FabCards.HNT
import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EquippedDaggerTokenSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def otherWeapon (hands : Subtype) : CardDef :=
  { id := ⟨"dagger-test-other-weapon"⟩
    front := {
      name := "Fixture weapon", types := [.weapon], subtypes := [.sword, hands]
      power := some 1, abilities := [WTR.weaponAttackAbility 1] } }

private def board (source : CardDef) (hands : Subtype := .oneHanded) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[source, HNT.HNT_053, otherWeapon hands]⟩
      active := some payer, turn := 5, phase := .actionPhase
      pending := [.priority payer 0], turnOrder := [payer, opponent] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 5, resources := 12 }

private def equipped (s : GameState) : Nat :=
  (s.zone (.player payer .weapon)).countP fun id =>
    (s.cardDefOf? id).any (·.id == HNT.HNT_053.id)

private def resolveTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def discard (hands : Option Subtype) : Option Bool := do
  let card := IAR.IAR_243_R
  let s := board card (hands.getD .oneHanded)
  let (s, _) ← match hands with
    | none => some (s, ⟨0⟩)
    | some kind => placeCard s payer .weapon (otherWeapon kind)
  let (s, hand) ← placeInHand s payer card
  let done ← runActions s (⟨.player payer, .activateAbility hand 0⟩ :: passBoth)
  let [discarded] := done.zone (.player payer .graveyard) | none
  let expected := match hands with | none => 2 | some .twoHanded => 0 | some _ => 1
  return equipped done == expected && (done.cardDefOf? discarded).any (·.id == card.id)

private def whittle (card : CardDef) (marked : Bool) : Option Bool := do
  let s := board card
  let s := if marked then markPlayer s opponent else s
  let (s, source) ← placeInHand s payer card
  let entered ← runActions s (⟨.player payer, .playCard source⟩ :: passBoth)
  let settled ← if marked then resolveTrigger entered else some entered
  return equipped settled == (if marked then 1 else 0) &&
    settled.pendingTriggers.isEmpty && (settled.zone (.player payer .permanent)).isEmpty

private def attack (card : CardDef) (power : Nat) (marked : Bool) : Option Bool := do
  let s := board card
  let s := if marked then markPlayer s opponent else s
  let (s, source) ← placeInHand s payer card
  let settled ← runActions s (⟨.player payer, .playCard source⟩ :: passBoth)
  let [dagger] := settled.zone (.player payer .weapon) | none
  let s ← runActions settled (⟨.player payer, .attackWeapon dagger⟩ :: passBoth)
  let s ← if marked then resolveTrigger s else some s
  let link ← s.combat.bind CombatChain.activeLink?
  return link.attackSource == some dagger && linkHasKeyword s link .stealth &&
    linkAttackPower s link == 1 + power && linkHasKeyword s link .goAgain == marked

#guard discard none == some true
#guard discard (some .oneHanded) == some true
#guard discard (some .twoHanded) == some true

#guard [HNT.HNT_020_R, HNT.HNT_021_Y, HNT.HNT_022_B].all fun card =>
  whittle card true == some true && whittle card false == some true

#guard [(HNT.HNT_026_R, 3), (HNT.HNT_027_Y, 2), (HNT.HNT_028_B, 1)].all fun (card, power) =>
  attack card power true == some true && attack card power false == some true

private def occupiesChain (hands : Subtype) : Option Bool := do
  let card := IAR.IAR_243_R
  let (s, weapon) ← placeCard (board card hands) payer .weapon (otherWeapon hands)
  let (s, hand) ← placeInHand s payer card
  let s ← runActions s (⟨.player payer, .attackWeapon weapon⟩ :: passBoth)
  let done ← runActions s (⟨.player payer, .activateAbility hand 0⟩ :: passBoth)
  let link ← done.combat.bind CombatChain.activeLink?
  return (done.zone .combatChain).contains weapon && link.attackSourceOrigin == some (.player payer .weapon) &&
    equipped done == (if hands == .twoHanded then 0 else 1)

#guard occupiesChain .oneHanded == some true
#guard occupiesChain .twoHanded == some true

end FabTest.EquippedDaggerTokenSimulations
