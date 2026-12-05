module

import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.MpwMomentsPeace

open Fab FabCards FabTest.CruSimulationFixtures

private def peace := MPW.MPW_075_B
private def weapon (subtype : Subtype) : CardDef := {
  id := ⟨if subtype == .sword then "Peace Sword" else "Peace Axe"⟩, front := {
    name := "Fixture Weapon", types := [.weapon], subtypes := [subtype, .oneHanded],
    power := some 4, abilities := [WTR.weaponAttackAbility 0] } }
private def ally : CardDef := {
  id := ⟨"Peace Ally"⟩, front := {
    name := "Fixture Ally", types := [.action], subtypes := [.ally], life := some 8 } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[peace, weapon .sword, weapon .axe, ally]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def defend (a : ActionKind) : Action := ⟨.player opponent, a⟩
private def attacked (subtype : Subtype) : Option (GameState × ObjId × ObjId) := do
  let (s, blade) ← placeCard board payer .weapon (weapon subtype)
  let (s, other) ← placeCard s payer .weapon (weapon .sword)
  let (s, block) ← placeInHand s opponent peace
  let attacks ← runActions s (act (.attackWeapon blade) :: passBoth ++ passBoth)
  let blocking ← runActions attacks [defend (.defendCard block), defend .defendDone]
  return (blocking, blade, other)

private def protectsFromSameSword : Option Bool := do
  let (blocking, blade, other) ← attacked .sword
  let [trigger] := blocking.pendingTriggers | none
  let protectedState ← resolveSingleTrigger blocking
  let landed ← runActions protectedState (passBoth ++ passBoth ++ passBoth)
  let held := { landed with activeEffects := landed.activeEffects ++ [{
    id := landed.nextTimestamp, source := blade, controller := payer, target := .obj blade,
    op := .allowWeaponAttack, timestamp := ⟨landed.nextTimestamp⟩ }] }
  let (withAlly, friend) ← placeCard held opponent .permanent ally
  return peace.wfBool && trigger.controller == opponent &&
    landed.lifeOf opponent == 28 && attackSourceTargetRestrictions held blade == [opponent] &&
    (legalActions held).contains (act (.attackWeapon other)) &&
    !(legalActions held).contains (act (.attackWeapon blade)) &&
    (legalActions withAlly).contains (act (.attackWeapon blade)) &&
    attackRecipientChoices withAlly payer (some blade) == [.ally friend]

#guard protectsFromSameSword == some true
#guard (attacked .axe).any (fun (s, _, _) => s.pendingTriggers.isEmpty)

end FabTest.MpwMomentsPeace
