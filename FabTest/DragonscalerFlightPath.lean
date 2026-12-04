module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.DragonscalerFlightPath

open Fab FabCards FabTest.CruSimulationFixtures

private def boots := HNT.HNT_143

private def attacker (ally : Bool) : CardDef := {
  id := ⟨if ally then "Flight Path fixture ally" else "Flight Path fixture weapon"⟩
  front := {
    name := if ally then "Fixture Draconic Ally" else "Fixture Draconic Weapon"
    types := if ally then [.action] else [.weapon]
    subtypes := if ally then [.ally] else [.sword, .oneHanded]
    supertypes := [.talent .draconic], power := some 2, life := if ally then some 3 else none
    abilities := if ally then [
      .activated .action true { actionPoints := 1, resources := 1 } [] none false { body := .prim .allyAttack }]
    else [WTR.weaponAttackAbility 1] } }

private def board (source : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[source, boots]⟩, active := some payer
    turn := 3, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (ally : Bool) : Option Bool := do
  let card := attacker ally
  let (s, source) ← placeCard (board card) payer (if ally then .permanent else .weapon) card
  let (s, legs) ← placeCard s payer .legs boots
  let swing := act (if ally then .activateAbility source 0 else .attackWeapon source)
  let first ← runActions s (swing :: passBoth)
  let original ← first.combat.bind CombatChain.activeLink?
  let target ← original.attack
  let granted ← runActions first (act (.activateAbility legs 0 (some target)) :: passBoth)
  let modified ← granted.combat.bind CombatChain.activeLink?
  let defending ← runActions granted passBoth
  let resolved ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth ++ passBoth)
  let second ← runActions resolved (swing :: passBoth)
  let linked ← second.combat.bind CombatChain.activeLink?
  return boots.wfBool && linkHasKeyword granted modified .goAgain && granted.locate legs == none &&
    (granted.poolOf payer).resources == 1 &&
    granted.activeEffects.any (fun e => e.allowsWeaponAttack payer source) &&
    linked.attackSource == some source && linked.linkId != original.linkId &&
    !(second.activeEffects.any (fun e => e.allowsWeaponAttack payer source)) &&
    second.activatedThisTurn.count (source, 0) == 2

private def beforeLink : Option Bool := do
  let card := attacker false
  let (s, source) ← placeCard (board card) payer .weapon card
  let (s, legs) ← placeCard s payer .legs boots
  let stacked ← runActions s [act (.attackWeapon source)]
  let [pendingAttack] := stacked.zone .stack | none
  let granted ← runActions stacked (act (.activateAbility legs 0 (some pendingAttack)) :: passBoth)
  let attacking ← runActions granted passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (granted.poolOf payer).resources == 0 && linkHasKeyword attacking link .goAgain

#guard scenario false == some true
#guard scenario true == some true
#guard beforeLink == some true

end FabTest.DragonscalerFlightPath
