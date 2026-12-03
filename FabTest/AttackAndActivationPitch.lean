module

import FabCards.DYN
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.AttackAndActivationPitch

open Fab FabCards FabTest.CruSimulationFixtures

private def pitched (attack : Bool) (pitch : Nat) (power : Int := 6) : CardDef :=
  let name := "Pitch classification fixture " ++ toString (attack, pitch, power)
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := if attack then [.attack] else []
               pitch := some pitch, power := if attack then some power else none } }

private def board (cards : List CardDef) (funding : Nat := 0) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [ARC.ARC_112]⟩,
    active := some payer, phase := .actionPhase, turn := 3, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 2, resources := funding }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def claw (power : Int) : Option Bool := do
  let card := PEN.PEN_001
  let payment := pitched true 2 power
  let (s, weapon) ← placeCard (board [card, payment]) payer .weapon card
  let (s, pay) ← placeInHand s payer payment
  let after ← runActions s ([act (.attackWeapon weapon), act (.pitchCard pay)] ++ passBoth)
  let link ← after.combat.bind CombatChain.activeLink?
  return card.wfBool && (after.obj? weapon).any (·.tapped) &&
    (after.poolOf payer).resources == 0 && linkAttackPower after link == (if power ≥ 6 then 4 else 3)

#guard [5, 6, 7].all fun power => claw power == some true

private def annals (mixed funded : Bool) : Option Bool := do
  let card := DYN.DYN_172
  let first := pitched true 1
  let second := pitched (!mixed) 2
  let evidence := pitched false 3
  let (s, book) ← placeCard (board [card, first, second, evidence] (if funded then 3 else 0)) payer .weapon card
  let (s, a) ← placeInHand s payer first
  let (s, b) ← placeInHand s payer second
  let (s, top) ← placeCard s payer .deck evidence
  let actions := if funded then [] else [act (.pitchCard a), act (.pitchCard b)]
  let used ← runActions s (act (.activateAbility book 0) :: (actions ++ passBoth))
  return card.wfBool && (used.locate top).isNone && used.drewCardThisTurn.contains payer &&
    (used.poolOf payer).resources == 0 && !(legalActions used).contains (act (.activateAbility book 0)) &&
    controlledPermanentCount used payer ARC.ARC_112.id == (if mixed && !funded then 1 else 0)

#guard [true, false].all fun mixed => [true, false].all fun funded => annals mixed funded == some true

private def crossing (mixed : Bool) : Option Bool := do
  let card := DYN.DYN_173_Y
  let first := pitched true 1
  let second := pitched (!mixed) 2
  let evidence := pitched false 3
  let (s, attack) ← placeInHand (board [card, first, second, evidence]) payer card
  let (s, a) ← placeInHand s payer first
  let (s, b) ← placeInHand s payer second
  let (s, top) ← placeCard s payer .deck evidence
  let (s, discard) ← placeInHand s opponent evidence
  let (s, otherInHand) ← placeInHand s opponent evidence
  let defended ← runActions s ([act (.playCard attack), act (.pitchCard a), act (.pitchCard b)] ++ passBoth ++ passBoth)
  let link ← defended.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let damage ← runActions defended (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let declared ← if mixed then resolveSingleTrigger damage else some damage
  let settled ← if mixed then runActions declared [⟨.player opponent, .pickDiscardCard discard⟩] else some declared
  let again := queueCardTriggers settled (sourceDamageTriggers settled (some opponent) 1 source .arcane)
  return card.wfBool && (sourceDamageTriggers defended (some payer) 1 source .arcane).isEmpty &&
    (sourceDamageTriggers defended (some opponent) 1 source .arcane).isEmpty == !mixed &&
    again.pendingTriggers.isEmpty &&
    damage.pendingTriggers.length == (if mixed then 1 else 0) &&
    (settled.locate discard).isNone == mixed && (settled.locate top).isNone == mixed &&
    settled.locate otherInHand == some (.player opponent .hand) &&
    settled.lifeOf opponent == 14

#guard [true, false].all fun mixed => crossing mixed == some true

end FabTest.AttackAndActivationPitch
