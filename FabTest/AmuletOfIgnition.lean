module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.AmuletOfIgnition

open Fab FabCards FabTest.CruSimulationFixtures

private def amulet := EVR.EVR_179_Y
private def spell : CardDef := {
  id := ⟨"Ignition Spell"⟩, front := {
    name := "Ignition Spell", types := [.instant], cost := some { resources := 1 } } }

private def abilityCard (name : String) (resources : Nat) : CardDef := {
  id := ⟨name⟩, front := {
    name, types := [.action], subtypes := [.item], cost := some { actionPoints := 1 }
    abilities := [.activated .instant false { resources } [] none false { body := .nop }] } }

private def free := abilityCard "Free Ignition" 0
private def paid := abilityCard "Paid Ignition" 2
private def weapon : CardDef := {
  id := ⟨"Ignition Sword"⟩, front := {
    name := "Ignition Sword", types := [.weapon], subtypes := [.sword], power := some 3,
    abilities := [.activated .action true { resources := 2 } [] none false { body := .prim .weaponAttack }] } }

private def board (resources : Nat) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[amulet, spell, free, paid, weapon]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources, actionPoints := 1 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def other (a : ActionKind) : Action := ⟨.player opponent, a⟩

private def discountsCardPlaysNever : Option Bool := do
  let (s, first) ← placeCard (board 2) payer .permanent amulet
  let (s, second) ← placeCard s payer .permanent amulet
  let (s, opponentAbility) ← placeCard s opponent .permanent free
  let (s, nextAbility) ← placeCard s payer .permanent paid
  let (s, instant) ← placeInHand s payer spell
  let used ← runActions s [act (.activateAbility first 0)]
  let resolved ← runActions used passBoth
  let opponentResolved ← runActions resolved
    ([act .pass, other (.activateAbility opponentAbility 0)] ++ passBoth.reverse)
  let cast ← runActions opponentResolved ([act (.playCard instant)] ++ passBoth)
  let discounted ← runActions cast [act (.activateAbility nextAbility 0)]
  return amulet.wfBool && !(used.zone (.player payer .permanent)).contains first &&
    (runActions resolved [act (.activateAbility second 0)]).isNone &&
    nextActivationDiscount opponentResolved payer == 1 && nextActivationDiscount opponentResolved opponent == 0 &&
    (cast.poolOf payer).resources == 1 && nextActivationDiscount cast payer == 1 &&
    (discounted.poolOf payer).resources == 0 && nextActivationDiscount discounted payer == 0

private def afterEarlierCardOrAbility : Option Bool := do
  let (s, item) ← placeCard (board 1) payer .permanent amulet
  let (s, instant) ← placeInHand s payer spell
  let (s, freeAbility) ← placeCard s payer .permanent free
  let cast ← runActions s [act (.playCard instant)]
  let used ← runActions s [act (.activateAbility freeAbility 0)]
  return (runActions cast [act (.activateAbility item 0)]).isNone &&
    (runActions used [act (.activateAbility item 0)]).isNone

private def freeAbilityUsesDiscount : Option Bool := do
  let (s, item) ← placeCard (board 1) payer .permanent amulet
  let (s, freeAbility) ← placeCard s payer .permanent free
  let resolved ← runActions s ([act (.activateAbility item 0)] ++ passBoth)
  let used ← runActions resolved [act (.activateAbility freeAbility 0)]
  return nextActivationDiscount resolved payer == 1 && nextActivationDiscount used payer == 0 &&
    (used.poolOf payer).resources == 1

private def weaponActivation : Option Bool := do
  let (s, item) ← placeCard (board 1) payer .permanent amulet
  let (s, sword) ← placeCard s payer .weapon weapon
  let funded := s.setPool payer { resources := 2, actionPoints := 1 }
  let used ← runActions funded [act (.attackWeapon sword)]
  let resolved ← runActions s ([act (.activateAbility item 0)] ++ passBoth)
  let attack ← runActions resolved [act (.attackWeapon sword)]
  return (runActions used [act (.activateAbility item 0)]).isNone &&
    (attack.poolOf payer).resources == 0 &&
    attack.paidAbilityActivationsThisTurn.contains payer && nextActivationDiscount attack payer == 0

#guard discountsCardPlaysNever == some true
#guard afterEarlierCardOrAbility == some true
#guard freeAbilityUsesDiscount == some true
#guard weaponActivation == some true

end FabTest.AmuletOfIgnition
