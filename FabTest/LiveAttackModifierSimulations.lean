module

import FabCards.HNT
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.LiveAttackModifierSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def blade (kind : Subtype) (power : Int) (draconic : Bool := false) : CardDef :=
  WTR.draftCard {
    id := ⟨"fixture-live-attack-weapon"⟩
    front := {
      name := "Fixture weapon", types := [.weapon], subtypes := [kind, .oneHanded], power := some power
      supertypes := if draconic then [.talent .draconic] else [.generic] } }
    [WTR.weaponAttackAbility 1]

private def reaction : CardDef := {
  id := ⟨"fixture-live-attack-instant"⟩
  front := { name := "Fixture attack power", types := [.instant], playEffect := some {
    body := .grant (.obj .currentAttack) (.addPower (.const 1)) .thisChainLink } } }

private def armor : CardDef := {
  id := ⟨"fixture-live-attack-armor"⟩
  front := { name := "Fixture armor", types := [.equipment], subtypes := [.chest], defense := some 2 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨armor :: reaction :: cards⟩, active := some payer, turn := 5
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 12 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def unsheathed (base : Nat) (response : Bool) : Option Bool := do
  let card := ROS.ROS_248_R
  let sword := blade .sword (Int.ofNat base)
  let (s, weapon) ← placeCard (board [card, sword]) payer .weapon sword
  let (s, source) ← placeInHand s payer card
  let (s, buff) ← placeInHand s payer reaction
  let ready ← runActions s (act (.playCard source) :: passBoth)
  let attacking ← runActions ready (act (.attackWeapon weapon) :: passBoth)
  let [trigger] := attacking.pendingTriggers | none
  let stacked ← runActions attacking [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let boosted ← if response then runActions stacked (act (.playCard buff) :: passBoth) else some stacked
  let resolved ← runActions boosted passBoth
  let link ← resolved.combat.bind CombatChain.activeLink?
  let actual := base + 3 + (if response then 1 else 0)
  let remaining := resolved.activeEffects.any fun effect => match effect.target with
    | .nextAttack _ => true | _ => false
  return objEffectivePower resolved weapon == some (Int.ofNat base) && linkAttackPower resolved link == actual &&
    linkHasKeyword resolved link .goAgain == (2 * base < actual) && !remaining

#guard [2, 3, 4].all fun base => [false, true].all fun response => unsheathed base response == some true

private def forge (card : CardDef) (piercing : Nat) (kind : Subtype) (blocks : Bool) : Option Bool := do
  let weaponCard := blade kind 3
  let (s, weapon) ← placeCard (board [card, weaponCard]) payer .weapon weaponCard
  let (s, source) ← placeInHand s payer card
  let (s, plate) ← placeCard s opponent .chest armor
  let ready ← runActions s (act (.playCard source) :: passBoth)
  let defending ← runActions ready (act (.attackWeapon weapon) :: passBoth ++ passBoth)
  let blocking ← if blocks then runActions defending [defend (.defendCard plate)] else some defending
  let link ← blocking.combat.bind CombatChain.activeLink?
  let blade := kind == .sword || kind == .dagger
  return linkHasKeyword blocking link (.piercing piercing) == blade &&
    !(blocking.characteristics weapon).any (·.keywords.contains (.piercing piercing)) &&
    linkAttackPower blocking link == 3 + (if blade && blocks then piercing else 0) &&
    linkAttackPower blocking.finishTurnEffects link == 3

#guard [(DYN.DYN_085_R, 3), (DYN.DYN_086_Y, 2), (DYN.DYN_087_B, 1)].all fun (card, power) =>
  [Subtype.sword, .dagger, .club].all fun kind =>
    [false, true].all fun blocks => forge card power kind blocks == some true

private def rake (own draconic : Bool) : Option Bool := do
  let card := HNT.HNT_156_R
  let weaponCard := blade .sword 3 draconic
  let (s, weapon) ← placeCard (board [card, weaponCard]) payer .weapon weaponCard
  let (s, source) ← placeInHand s (if own then payer else opponent) card
  let attacking ← runActions s (act (.attackWeapon weapon) :: passBoth)
  let boosted ← if own then runActions attacking (act (.playCard source) :: passBoth)
    else runActions attacking ([act .pass, defend (.playCard source)] ++ passBoth.reverse)
  let link ← boosted.combat.bind CombatChain.activeLink?
  return objEffectivePower boosted weapon == some 3 &&
    linkAttackPower boosted link == (if draconic then 4 else 3) &&
    linkAttackPower boosted.finishTurnEffects link == 3

#guard [false, true].all fun own => [false, true].all fun draconic => rake own draconic == some true

end FabTest.LiveAttackModifierSimulations
