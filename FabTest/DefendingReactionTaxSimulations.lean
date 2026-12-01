module

import FabCards.CRU
import FabTest.CruSimulationFixtures
meta import FabCards.CRU
meta import FabTest.CruSimulationFixtures

namespace FabTest.DefendingReactionTaxSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def weapon : CardDef :=
  { id := ⟨"tax-fixture-weapon"⟩
    front := {
      name := "Fixture weapon", types := [.weapon], subtypes := [.sword, .oneHanded]
      power := some 2, abilities := [WTR.weaponAttackAbility 0] } }

private def reaction : CardDef :=
  { id := ⟨"tax-fixture-defense"⟩
    front := {
      name := "Fixture defense", types := [.defenseReaction], defense := some 2
      cost := some {} } }

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, weapon, reaction]⟩, active := some payer, turn := 8
      phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  let ready := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 5 }
  ready.setPool opponent { resources := 2 }

private def hasTax (s : GameState) : Bool :=
  s.activeEffects.any (·.target == .nextDefendingHeroPlay { types := [.defenseReaction] })

private def dauntless (card : CardDef) (bonus : Nat) : Option Bool := do
  let (s, sword) ← placeCard (board card) payer .weapon weapon
  let (s, preparedCard) ← placeInHand s payer card
  let (s, defenseOne) ← placeInHand s opponent reaction
  let (s, defenseTwo) ← placeInHand s opponent reaction
  let prepared ← runActions s (⟨.player payer, .playCard preparedCard⟩ :: passBoth)
  let attacking ← runActions prepared (⟨.player payer, .attackWeapon sword⟩ :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let preparingDefense ← runActions attacking passBoth
  let ready ← runActions preparingDefense
    ([⟨.player opponent, .defendDone⟩] ++ passBoth ++ [⟨.player payer, .pass⟩])
  let first ← runActions ready [⟨.player opponent, .playCard defenseOne⟩]
  let second ← runActions first [⟨.player opponent, .playCard defenseTwo⟩]
  return linkAttackPower attacking link == 2 + bonus && hasTax ready && !hasTax first &&
    (ready.poolOf opponent).resources == 2 &&
    (first.poolOf opponent).resources == 1 && (second.poolOf opponent).resources == 1 &&
    (second.zone .stack).length == 2

#guard [(CRU.CRU_085_R, 3), (CRU.CRU_086_Y, 2), (CRU.CRU_087_B, 1)].all fun (card, n) =>
  dauntless card n == some true

end FabTest.DefendingReactionTaxSimulations
