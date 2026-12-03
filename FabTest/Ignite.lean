module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.Ignite

open Fab FabCards FabTest.CruSimulationFixtures

private def ignite := HNT.HNT_058_R
private def draconic := Supertype.talent .draconic

private def attack (tagged : Bool) : CardDef := {
  id := ⟨if tagged then "Ignite fixture Draconic attack" else "Ignite fixture generic attack"⟩
  front := {
    name := "Fixture Attack", supertypes := if tagged then [draconic] else [],
    types := [.action], subtypes := [.attack], power := some 2,
    cost := some { actionPoints := 1, resources := 1 } } }

private def sword : CardDef := {
  id := ⟨"Ignite fixture weapon"⟩
  front := {
    name := "Fixture Sword", supertypes := [draconic], types := [.weapon],
    subtypes := [.sword, .oneHanded], power := some 1, abilities := [WTR.weaponAttackAbility 1] } }

private def item : CardDef := {
  id := ⟨"Ignite fixture item"⟩
  front := {
    name := "Fixture Item", supertypes := [draconic], types := [.action], subtypes := [.item],
    abilities := [.activated .instant false { resources := 1 } [{ cost := .destroySelf }] none false {}] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[ignite, attack true, attack false, sword, item, HNT.HNT_167]⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def igniteChain (s : GameState) (fealty : Option ObjId := none) : Option GameState := do
  let (s, id) ← placeInHand s payer ignite
  let after ← runActions s (act (.playCard id) :: passBoth)
  let active ← match fealty with
    | none => resolveSingleTrigger after
    | some loyalty => do
      let [trigger] := after.pendingTriggers | none
      runActions after ([act (.pickTriggerStart payer), act (.pickTrigger trigger.id),
        act (.activateAbility loyalty 0 none)] ++ passBoth ++ passBoth)
  runActions active (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth ++ passBoth)

private def discount (s : GameState) : Nat := cardPlayOrActivationDiscount s payer [draconic]

private def play (fealty : Bool) : Option Bool := do
  let (s, loyalty) ← placeCard board payer .permanent HNT.HNT_167
  let (s, card) ← placeInHand s payer (attack (!fealty))
  let next ← igniteChain s (if fealty then some loyalty else none)
  let announced ← runActions next [act (.playCard card)]
  let linked ← runActions announced passBoth
  let link ← linked.combat.bind CombatChain.activeLink?
  let first ← next.combat.bind CombatChain.activeLink?
  return ignite.wfBool && discount next == 1 && discount announced == 0 &&
    (announced.poolOf payer).resources == 0 && (announced.poolOf payer).actionPoints == 0 &&
    link.linkId != first.linkId && link.attackLki.supertypes.contains draconic

private def activation (weapon : Bool) : Option Bool := do
  let (s, source) ← if weapon then placeCard board payer .weapon sword
    else placeCard board payer .permanent item
  let next ← igniteChain s
  let declaration := if weapon then .attackWeapon source else .activateAbility source 0 none
  let armed ← runActions next [act declaration]
  return discount next == 1 && discount armed == 0 &&
    (armed.poolOf payer).resources == 0 && (armed.poolOf payer).actionPoints == (if weapon then 0 else 1) &&
    (weapon || !(armed.zone (.player payer .permanent)).contains source)

private def unmatchedAndClosed : Option Bool := do
  let s := board.setPool payer { actionPoints := 1, resources := 1 }
  let (s, card) ← placeInHand s payer (attack false)
  let next ← igniteChain s
  let announced ← runActions next [act (.playCard card)]
  let closed := (closeCombatChainStep next).1
  return discount announced == 1 && (announced.poolOf payer).resources == 0 &&
    closed.combat.isNone && discount closed == 0 &&
    !(closed.activeEffects.any fun effect => effect.cardPlayOrActivationDiscount payer [draconic] > 0)

private def fealtyUsesDiscount : Option Bool := do
  let (s, loyalty) ← placeCard board payer .permanent HNT.HNT_167
  let next ← igniteChain s
  let prepared ← runActions next (act (.activateAbility loyalty 0 none) :: passBoth)
  return discount next == 1 && discount prepared == 0 &&
    prepared.activeEffects.any (·.op == .nextPlayedCardSupertype draconic)

#guard play false == some true
#guard play true == some true
#guard fealtyUsesDiscount == some true
#guard activation true == some true
#guard activation false == some true
#guard unmatchedAndClosed == some true

end FabTest.Ignite
