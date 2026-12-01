module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.FealtyActivitySimulations

open Fab FabTest.CruSimulationFixtures

private def token := FabCards.HNT.HNT_167
private def attack := FabCards.WTR.WTR_203_R
private def tag : Supertype := .talent .draconic

private def instant (draconic : Bool) : CardDef :=
  { id := ⟨if draconic then "fealty-draconic-test-instant" else "fealty-other-test-instant"⟩
    front := { name := "Fealty fixture instant", types := [.instant], cost := some {},
               supertypes := if draconic then [tag] else [.generic] } }

private def board (other : List CardDef := []) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[token, attack, instant true, instant false] ++ other⟩,
      turn := 4, active := some payer, turnOrder := [payer, opponent], phase := .actionPhase,
      pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 2, resources := 8 }

private def play (p : PlayerId) (id : ObjId) : Action := ⟨.player p, .playCard id⟩

private def placedToken (s : GameState) : Option (GameState × ObjId) := do
  let s := createTokens s payer token.id 1
  let oid ← (s.zone (.player payer .permanent)).head?
  return (s, oid)

private def firstOwnCard : Option Bool := do
  let (s, source) ← placedToken board
  let (s, rival) ← placeInHand s opponent (instant false)
  let (s, own) ← placeInHand s payer attack
  let (s, later) ← placeInHand s payer (instant false)
  let activated ← runActions s (⟨.player payer, .activateAbility source 0⟩ :: passBoth)
  let rivalCast ← runActions activated [⟨.player payer, .pass⟩, play opponent rival]
  let rivalLayer ← (rivalCast.zone .stack).head?
  let completed ← runActions rivalCast passBoth.reverse
  let ownCast ← runActions completed [play payer own]
  let ownLayer ← (ownCast.zone .stack).head?
  let chained ← runActions ownCast passBoth
  let link ← chained.combat.bind CombatChain.activeLink?
  let another ← runActions chained [play payer later]
  let laterLayer ← (another.zone .stack).head?
  let live (s : GameState) (id : ObjId) := (s.characteristics id).any (·.supertypes.contains tag)
  return !(activated.locate source).isSome && !live rivalCast rivalLayer &&
    live ownCast ownLayer && chained.linkHasSupertype link tag && !live another laterLayer &&
    chained.supertypesPlayedThisTurn.contains (payer, tag)

#guard firstOwnCard == some true

private def endPhase (created played : Bool) : Option Bool := do
  let (s, source) ← placedToken board
  let prepared ← if created then do
    let run := Frame.run payer source false [] [.prim (.createToken .controller token.id 1)]
    let (s, _) ← (advance 64 { s with pending := run :: s.pending } []).toOption
    some s
  else some s
  let withPlay ← if played then do
    let (s, id) ← placeInHand prepared payer (instant true)
    runActions s (play payer id :: passBoth)
  else some prepared
  let (ending, _) ← microStep { withPlay with pending := [.endPhaseStart payer] }
  let fires := ending.pendingTriggers.any (·.source == source)
  return fires == (!created && !played)

#guard endPhase false false == some true
#guard endPhase true false == some true
#guard endPhase false true == some true
#guard endPhase true true == some true

private def earlierLink : CombatChain :=
  { step := .resolution
    links := [{
      linkId := ⟨1⟩
      attacker := payer
      defender := opponent
      attackLki := {
        name := "Fixture previous Draconic attack"
        cardId := none
        owner := payer
        controller := payer
        supertypes := [tag] } }] }

private def cardAttack (card : CardDef) (threshold : Bool) : Option Bool := do
  let start := board [card]
  let start := { start with combat := if threshold then some earlierLink else none }
  let (s, source) ← placeInHand start payer card
  let attacking ← runActions s (play payer source :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  if threshold then
    let [trig] := attacking.pendingTriggers | none
    let settled ← runActions attacking ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trig.id⟩] ++ passBoth)
    return linkHasKeyword attacking link .goAgain &&
      controlledPermanentCount settled payer token.id == 1
  else return !(linkHasKeyword attacking link .goAgain) && attacking.pendingTriggers.isEmpty

#guard [FabCards.HNT.HNT_059_R, FabCards.HNT.HNT_060_R].all fun card =>
  cardAttack card true == some true && cardAttack card false == some true

private def dagger : CardDef :=
  { id := ⟨"fealty-fixture-dagger"⟩, front :=
    { name := "Fixture dagger", types := [.weapon], subtypes := [.dagger, .oneHanded],
      supertypes := [tag], power := some 2, abilities := [FabCards.WTR.weaponAttackAbility 1] } }

private def cardReaction (card : CardDef) (bonus : Nat) (threshold : Bool) : Option Bool := do
  let start := board [card, dagger]
  let start := { start with combat := if threshold then some earlierLink else none }
  let (s, weapon) ← placeCard start payer .weapon dagger
  let (s, id) ← placeInHand s payer card
  let attacking ← runActions s (⟨.player payer, .attackWeapon weapon⟩ :: (passBoth ++ passBoth))
  let window ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth)
  let settled ← runActions window (play payer id :: passBoth)
  let link ← settled.combat.bind CombatChain.activeLink?
  return linkAttackPower settled link == 2 + bonus &&
    controlledPermanentCount settled payer token.id == (if threshold then 1 else 0)

#guard [(FabCards.HNT.HNT_103_R, 2), (FabCards.HNT.HNT_104_R, 3)].all
  fun (card, bonus) => cardReaction card bonus true == some true && cardReaction card bonus false == some true

end FabTest.FealtyActivitySimulations
