module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.HuntedWeaponSupport

open Fab FabCards FabTest.CruSimulationFixtures

private def savor := HNT.HNT_198_R
private def senses := HNT.HNT_118_Y

private def dagger : CardDef := {
  id := ⟨"Hunted dagger fixture"⟩
  front := {
    name := "Fixture Dagger", types := [.weapon], subtypes := [.dagger, .oneHanded],
    power := some 2, abilities := [WTR.weaponAttackAbility 0] } }

private def strike : CardDef := {
  id := ⟨"Hunted attack fixture"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack],
    cost := some { actionPoints := 1 }, power := some 2 } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[savor, senses, dagger, strike]⟩,
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def setupSavor (marked : Bool) : Option (GameState × ObjId) := do
  let (s, weapon) ← placeCard board payer .weapon dagger
  let (s, spell) ← placeInHand s payer savor
  let (s, _) ← placeCard s payer .deck strike
  let s := if marked then markPlayer s opponent else s
  let prepared ← runActions s (act (.playCard spell) :: passBoth)
  return (prepared, weapon)

private def hit (marked : Bool) : Option Bool := do
  let (prepared, weapon) ← setupSavor marked
  let defending ← runActions prepared (act (.attackWeapon weapon) :: passBoth ++ passBoth)
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let resolved ← if marked then resolveSingleTrigger hit else some hit
  return savor.wfBool && hit.lifeOf opponent == 24 && hit.pendingTriggers.length == (if marked then 1 else 0) &&
    resolved.delayedTriggers.length == (if marked then 0 else 1) &&
    (resolved.zone (.player payer .hand)).length == (if marked then 1 else 0)

private def flick : Option Bool := do
  let (unmarked, weapon) ← setupSavor false
  let (retained, unqualified) := firstDelayedFlickedDaggerHits unmarked
    [.flickedDaggerHit payer opponent weapon] unmarked.delayedTriggers
  let (remaining, queued) := firstDelayedFlickedDaggerHits (markPlayer unmarked opponent)
    [.flickedDaggerHit payer opponent weapon, .flickedDaggerHit payer opponent weapon] retained
  return unqualified.isEmpty && remaining.isEmpty && queued.length == 1

private def power (weaponAttack : Bool) (bonus : Int) : Option Bool := do
  let (s, aura) ← placeCard board payer .permanent senses
  let (s, source) ← placeCard s payer .weapon dagger
  let (s, attack) ← if weaponAttack then
      addObject s .combatChain {
        kind := .attackProxy source (some (captureLki s source payer)), owner := payer, controller := payer,
        timestamp := ⟨0⟩ }
    else placeCard s payer .hand strike
  let (s, attack) ← if weaponAttack then some (s, attack) else moveObj s attack .combatChain
  let link : ChainLink := {
    linkId := ⟨20⟩, attacker := payer, defender := opponent, attack := some attack,
    attackSource := if weaponAttack then some source else none,
    attackLki := captureLki s (if weaponAttack then source else attack) payer, powerBonus := bonus }
  let active := { s with combat := some { links := [link], step := .reaction } }
  let (gone, _) := destroyObject active aura
  let actual := linkAttackPower active link
  return senses.wfBool && actual == (2 + bonus + if weaponAttack then 1 else 0).toNat &&
    linkHasKeyword active link .goAgain == (weaponAttack && actual > 4) &&
    !linkHasKeyword gone link .goAgain

#guard hit true == some true
#guard hit false == some true
#guard flick == some true
#guard power true 1 == some true
#guard power true 2 == some true
#guard power false 3 == some true

end FabTest.HuntedWeaponSupport
