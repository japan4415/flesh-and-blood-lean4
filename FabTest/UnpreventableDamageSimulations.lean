module

import FabDriver.DecisionProgress
meta import FabDriver.DecisionProgress

import FabCards.ARC
import FabCards.HNT
import FabCards.MST
import FabCards.OUT
import FabCards.PRM.LGS
import FabTest.CruSimulationFixtures
meta import FabCards.ARC
meta import FabCards.HNT
meta import FabCards.MST
meta import FabCards.OUT
meta import FabCards.PRM.LGS
meta import FabTest.CruSimulationFixtures

namespace FabTest.UnpreventableDamageSimulations

open Fab FabTest.CruSimulationFixtures

private def bow := FabCards.ARC.ARC_040
private def ward : CardDef :=
  { id := ⟨"prevention-ward-fixture"⟩,
    front := { name := "Ward fixture", types := [.token], subtypes := [.aura], keywords := [.ward 3] } }
private def reaction : CardDef :=
  { id := ⟨"prevention-reaction-fixture"⟩,
    front := { name := "Attack reaction fixture", types := [.attackReaction], cost := some {} } }
private def dagger : CardDef :=
  { id := ⟨"prevention-weapon-fixture"⟩
    front :=
      { name := "Dagger fixture"
        types := [.weapon]
        subtypes := [.dagger, .oneHanded]
        power := some 2
        abilities := [.activated .action true { actionPoints := 1 } [] none false { body := .prim .weaponAttack }] } }

private def shielding : ReplacementEffect :=
  { id := 500, source := ⟨0⟩, controller := opponent, stage := .prevention, action := .shieldPrevent 8 }

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[bow, ward, reaction, dagger] ++ cards⟩, active := some payer,
      turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 8, actionPoints := 1 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def combatHit (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def basic (card : CardDef) (arrow : Bool) (withAim : Bool) (useWard : Bool) : Option Bool := do
  let initial := board [card]
  let prepared := if useWard then createTokens initial opponent ward.id 1
    else { initial with activeReplacements := [shielding] }
  let (armed, _) ← placeCard prepared payer .weapon bow
  let (s, id) ← placeCard armed payer (if arrow then .arsenal else .hand) card
  let ready := if withAim then updateSingleObject s id (·.addCounterVal .aim 1) else s
  let defending ← runActions ready (play id :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let dealt ← combatHit defending
  let expected := (card.front.power.getD 0).toNat + if withAim then 1 else 0
  return defending.combat.bind (FabDriver.combatDamage? defending) == some expected &&
    !linkDamagePreventable defending link && linkAttackPower defending link == expected &&
    dealt.lifeOf opponent == 30 - Int.ofNat expected &&
    controlledPermanentCount dealt opponent ward.id == 0 &&
    dealt.activeReplacements == (if useWard then [] else [shielding])

#guard [FabCards.OUT.OUT_030_R, FabCards.OUT.OUT_031_Y, FabCards.OUT.OUT_032_B].all fun card =>
  basic card false false false == some true && basic card false false true == some true
#guard [FabCards.OUT.OUT_121_R, FabCards.OUT.OUT_122_Y, FabCards.OUT.OUT_123_B].all fun card =>
  [true, false].all fun aimed => basic card true aimed false == some true && basic card true aimed true == some true

private def reactionCheck (card : CardDef) (paidReaction : Bool) : Option Bool := do
  let s := { board [card] with activeReplacements := [shielding] }
  let (s, extra) ← placeInHand s payer reaction
  let (ready, id) ← placeInHand s payer card
  let defending ← runActions ready (play id :: (passBoth ++ passBoth))
  let priority ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let changed ← if paidReaction then runActions priority (play extra :: passBoth) else some priority
  let link ← changed.combat.bind CombatChain.activeLink?
  let dealt ← runActions changed passBoth
  let expected := (card.front.power.getD 0).toNat + if paidReaction then 1 else 0
  return linkDamagePreventable changed link == !paidReaction && linkAttackPower changed link == expected &&
    dealt.lifeOf opponent == 30 - (if paidReaction then Int.ofNat expected else 0) &&
    dealt.activeReplacements == (if paidReaction then [shielding] else [{ shielding with action := .shieldPrevent (8 - expected) }])

#guard [FabCards.MST.MST_127_R, FabCards.MST.MST_128_Y, FabCards.MST.MST_129_B].all fun card =>
  reactionCheck card false == some true && reactionCheck card true == some true

private def batter : Option Bool := do
  let card := FabCards.PRM.LGS.LGS_387_R
  let initial := { board [card] with activeReplacements := [shielding] }
  let (s, id) ← placeInHand initial payer card
  let defending ← runActions s (play id :: (passBoth ++ passBoth))
  let dealt ← combatHit defending
  return dealt.lifeOf opponent == 20 && dealt.activeReplacements == [shielding]

#guard batter == some true

private def projectedHit : Option Bool := do
  let (armed, weapon) ← placeCard (board []) payer .weapon dagger
  let s ← runActions armed (⟨.player payer, .attackWeapon weapon⟩ :: (passBoth ++ passBoth))
  let cc ← s.combat
  let fixed := { shielding with id := 501, action := .fixedPrevent 1 }
  let reduced := { s with activeReplacements := [fixed] }
  let hidden (cards : List ObjId) := { shielding with action := .discardInstantPrevent 1 cards }
  let dealt ← combatHit reduced
  return FabDriver.combatDamage? s cc == some 2 &&
    FabDriver.combatDamage? { s with activeReplacements := [hidden []] } cc == none &&
    FabDriver.combatDamage? { s with activeReplacements := [hidden [⟨42⟩]] } cc == none &&
    FabDriver.combatDamage? reduced cc == some 1 && dealt.lifeOf opponent == 29 &&
    FabDriver.combatDamage? { s with activeReplacements := [shielding] } cc == some 0 &&
    FabDriver.combatDamage? { s with activeReplacements := [fixed, shielding] } cc == none

#guard projectedHit == some true

private def jagged : Option Bool := do
  let card := FabCards.HNT.HNT_116_R
  let initial := { board [card] with activeReplacements := [shielding] }
  let (armed, weapon) ← placeCard initial payer .weapon dagger
  let (s, react) ← placeInHand armed payer card
  let defending ← runActions s (⟨.player payer, .attackWeapon weapon⟩ :: (passBoth ++ passBoth))
  let priority ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let strengthened ← runActions priority (play react :: passBoth)
  let link ← strengthened.combat.bind CombatChain.activeLink?
  let dealt ← runActions strengthened passBoth
  return !linkDamagePreventable strengthened link && linkAttackPower strengthened link == 5 &&
    dealt.lifeOf opponent == 25 && dealt.activeReplacements == [shielding]

#guard jagged == some true

#guard (
  let fixed : ReplacementEffect := { shielding with id := 501, action := .fixedPrevent 3 }
  let spellvoid : ReplacementEffect := { shielding with id := 502, source := ⟨99⟩, action := .spellvoidPrevent 3 }
  let event : ReplacementState := { event := .damage opponent .arcane 6, damagePreventable := false }
  let result := applyReplacementPipeline [502] [shielding, fixed, spellvoid] event
  remainingDamage result.event == 6 && result.destroyedSources == [⟨99⟩] &&
    keepDamageReplacements [shielding, fixed] result == [shielding])

end FabTest.UnpreventableDamageSimulations
