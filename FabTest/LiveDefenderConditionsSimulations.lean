module

import FabCards.HVY
import FabCards.MPW
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.MPW
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.LiveDefenderConditionsSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def warrior : CardDef :=
  { id := ⟨"defender-conditions-fixture-warrior"⟩, front := {
      name := "Fixture Warrior attack", supertypes := [.class_ .warrior], types := [.action],
      subtypes := [.attack], cost := some { actionPoints := 1 }, power := some 5, defense := some 1 } }

private def warriorAction : CardDef :=
  { warrior with
    id := ⟨"defender-conditions-fixture-warrior-action"⟩
    front := { warrior.front with subtypes := [] } }

private def guardian : CardDef :=
  { warrior with
    id := ⟨"defender-conditions-fixture-guardian"⟩
    front := { warrior.front with supertypes := [.class_ .guardian] } }

private def board (cards : List CardDef) : GameState :=
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[warrior, warriorAction, guardian, WTR.WTR_115, HVY.HVY_240] ++ cards⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 12 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩
private def defend (id : ObjId) : Action := ⟨.player opponent, .defendCard id⟩

private def cast (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (play id :: passBoth)

private def linkPower (s : GameState) : Option Nat :=
  (s.combat.bind CombatChain.activeLink?).map (linkAttackPower s)

private def goAgain (s : GameState) : Bool :=
  (s.combat.bind CombatChain.activeLink?).any fun link => linkHasKeyword s link .goAgain

private def resolveOne (s : GameState) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def engaged (card : CardDef) (bonus : Nat) : Option Bool := do
  let buffed ← cast (board [card]) card
  let (ready, first) ← placeInHand buffed opponent warriorAction
  let (ready, second) ← placeInHand ready opponent guardian
  let stack ← cast ready warrior
  let waiting ← runActions stack passBoth
  let nonAttack ← runActions waiting [defend first]
  let other ← runActions nonAttack [defend second]
  let current ← other.combat.bind CombatChain.activeLink?
  let [_, id] := current.defending | none
  let gone := (destroyObject other id).1
  return linkPower waiting == some (5 + bonus) &&
    !goAgain waiting && !goAgain nonAttack && goAgain other && !goAgain gone

#guard [(HVY.HVY_127_R,3), (HVY.HVY_128_Y,2), (HVY.HVY_129_B,1)].all fun (card, power) =>
  engaged card power == some true

private def steel (card : CardDef) (bonus : Nat) : Option Bool := do
  let (ready, sword) ← placeCard (board [card]) payer .weapon WTR.WTR_115
  let (ready, first) ← placeInHand ready opponent guardian
  let (ready, second) ← placeInHand ready opponent warriorAction
  let buffed ← cast ready card
  let waiting ← runActions buffed (⟨.player payer, .attackWeapon sword⟩ :: (passBoth ++ passBoth))
  let one ← runActions waiting [defend first]
  let two ← runActions one [defend second]
  let link ← two.combat.bind CombatChain.activeLink?
  let [_, id] := link.defending | none
  let gone := (destroyObject two id).1
  let prior := (WTR.WTR_115.front.power.getD 0).toNat + bonus
  return linkPower waiting == some prior && linkPower one == some prior &&
    linkPower two == some (prior + 1) && linkPower gone == some prior

#guard [(MPW.MPW_106_R,3), (MPW.MPW_107_Y,2), (MPW.MPW_108_B,1)].all fun (card, power) =>
  steel card power == some true

private def bash (card : CardDef) (tag : Supertype) (matchingHero : Bool) : Option Bool := do
  let hero : CardDef :=
    { id := ⟨"defender-conditions-fixture-hero"⟩, front := {
        name := "Test Hero", types := [.hero], supertypes := if matchingHero then [tag] else [.generic] } }
  let blocker := { guardian with
    id := ⟨"defender-conditions-bash-blocker"⟩
    front := { guardian.front with supertypes := [tag] } }
  let (ready, _) ← placeCard (board [card, hero, blocker]) opponent .hero hero
  let ready := createTokens ready opponent HVY.HVY_240.id 1
  let (ready, block) ← placeInHand ready opponent blocker
  let attack ← cast ready card
  let before ← runActions attack passBoth
  let after ← runActions before [defend block]
  let dealt ← runActions after (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let done ← if matchingHero then resolveOne dealt else some dealt
  return linkPower after == (linkPower before).map (· + 1) &&
    controlledPermanentCount done opponent HVY.HVY_240.id == (if matchingHero then 0 else 1)

#guard bash SUP.SUP_141_R (.class_ .guardian) true == some true
#guard bash SUP.SUP_141_R (.class_ .guardian) false == some true
#guard bash SUP.SUP_184_R (.class_ .brute) true == some true

private def runner (active : Bool) : Option Bool := do
  let original := HVY.HVY_156_R
  let card := if active then { original with front := {
    original.front with keywords := .goAgain :: original.front.keywords } } else original
  let waiting ← cast (board [card]) card
  let done ← if active then resolveOne waiting else some waiting
  return controlledPermanentCount done payer HVY.HVY_240.id == (if active then 1 else 0)

#guard runner false == some true
#guard runner true == some true

end FabTest.LiveDefenderConditionsSimulations
