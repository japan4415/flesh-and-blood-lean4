module

import FabCards.HVY
import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.WeaponHitGear

open Fab FabCards FabTest.CruSimulationFixtures

private def weapon (kind : Subtype) : CardDef :=
  { id := ⟨"weapon-hit-gear-fixture"⟩
    front := { name := "Fixture weapon", types := [.weapon], subtypes := [kind, .oneHanded]
               power := some 2, abilities := [WTR.weaponAttackAbility 0] } }

private def defender : CardDef :=
  { id := ⟨"weapon-hit-gear-fixture-block"⟩, front := { name := "Fixture block", types := [.action], defense := some 3 } }

private def act (action : ActionKind) : Action := ⟨.player payer, action⟩

private def weaponAttack (gear : CardDef) (zone : ZoneKind) (kind : Subtype) (hit : Bool) :
    Option (GameState × ObjId) := do
  let blade := weapon kind
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[gear, blade, defender, TCC.TCC_107]⟩, active := some payer,
      turn := 4, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let s := ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 1, resources := 1 }
  let (s, equipment) ← placeCard s payer zone gear
  let (s, id) ← placeCard s payer .weapon blade
  let (s, block) ← placeInHand s opponent defender
  let defending ← runActions s (act (.attackWeapon id) :: passBoth ++ passBoth)
  let choices := if hit then [] else [⟨.player opponent, .defendCard block⟩]
  let damage ← runActions defending (choices ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  return (damage, equipment)

private def couriers (kind : Subtype) (hit accept : Bool) : Option Bool := do
  let gear := MPW.DDD_006
  let (damage, id) ← weaponAttack gear .legs kind hit
  let counts := kind == .sword && hit
  let result ← if counts then do
      let choice ← resolveSingleTrigger damage
      runActions choice [act (.pickMay accept)]
    else some damage
  let active ← result.combat.bind CombatChain.activeLink?
  let gained := counts && accept
  let final ← runActions result passBoth
  return gear.wfBool && damage.pendingTriggers.length == (if counts then 1 else 0) &&
    (result.locate id).isNone == gained && linkHasKeyword result active .goAgain == gained &&
    (final.poolOf payer).actionPoints == (if gained then 1 else 0)

#guard [Subtype.sword, .dagger].all fun kind =>
  [false, true].all fun hit => [false, true].all fun accept => couriers kind hit accept == some true

private def bloodspill (hit accept : Bool) : Option Bool := do
  let gear := HVY.HVY_097
  let (damage, id) ← weaponAttack gear .chest .dagger hit
  let result ← if hit then do
      let choice ← resolveSingleTrigger damage
      runActions choice [act (.pickMay accept)]
    else some damage
  let paid := hit && accept
  return gear.wfBool && damage.pendingTriggers.length == (if hit then 1 else 0) &&
    result.locate id == some (.player payer .chest) &&
    (result.poolOf payer).resources == (if paid then 0 else 1) &&
    controlledPermanentCount result payer TCC.TCC_107.id == (if paid then 1 else 0)

#guard [false, true].all fun hit => [false, true].all fun accept => bloodspill hit accept == some true

end FabTest.WeaponHitGear
