module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.ReactionLinkHistory

open Fab FabCards FabTest.CruSimulationFixtures

private def boots := HNT.HNT_196
private def dagger := HNT.HNT_100

private def instant (draconic : Bool) : CardDef := {
  id := ⟨if draconic then "Fixture Draconic Instant" else "Fixture Generic Instant"⟩
  front := {
    name := "Fixture Instant", types := [.instant], cost := some {},
    supertypes := if draconic then [.talent .draconic] else [] } }

private def amulet : CardDef := {
  id := ⟨"Reaction Step Fixture Ability"⟩
  front := {
    name := "Fixture Amulet", types := [.action], subtypes := [.item],
    abilities := [.activated .instant false {} [] none false { body := .nop }] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[boots, dagger, instant true, instant false, amulet]⟩,
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 2 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def weapon (beforeEntry draconic : Bool) : Option Bool := do
  let (s, weapon) ← placeCard board payer .weapon dagger
  let (s, spell) ← placeInHand s payer (instant draconic)
  let stacked ← runActions s [act (.attackWeapon weapon)]
  let prepared ← if beforeEntry then runActions stacked (act (.playCard spell) :: passBoth) else some stacked
  let entered ← runActions prepared passBoth
  let before ← entered.combat.bind CombatChain.activeLink?
  let played ← if beforeEntry then some entered else runActions entered (act (.playCard spell) :: passBoth)
  let link ← played.combat.bind CombatChain.activeLink?
  let stale := { link with playedCardSupertypes := [] }
  return dagger.wfBool && linkAttackPower entered before == (if beforeEntry && draconic then 2 else 1) &&
    linkAttackPower played link == (if draconic then 2 else 1) &&
    linkHasKeyword played link .goAgain == draconic &&
    !linkHasKeyword played stale .goAgain

private def currentReaction (announceAbility : Bool) : Option Bool := do
  let (s, legs) ← placeCard board payer .legs boots
  let (s, weapon) ← placeCard s payer .weapon dagger
  let (s, spell) ← placeInHand s payer (instant false)
  let (s, source) ← placeCard s payer .permanent amulet
  let defendWindow ← runActions s (act (.attackWeapon weapon) :: passBoth ++ passBoth)
  let reaction ← runActions defendWindow (defend .defendDone :: passBoth)
  let target ← (reaction.combat.bind CombatChain.activeLink?).bind (·.attack)
  let useBoots := act (.activateAbility legs 0 (some target))
  let announcement := if announceAbility then act (.activateAbility source 0) else act (.playCard spell)
  let paid ← runActions reaction (announcement :: passBoth)
  let applied ← runActions paid (useBoots :: passBoth)
  let stillAttacking ← applied.combat.bind CombatChain.activeLink?
  return boots.wfBool && !(legalActions reaction).contains useBoots &&
    (legalActions paid).contains useBoots && (applied.locate legs).isNone &&
    linkHasKeyword applied stillAttacking .goAgain

#guard [true, false].all fun duringLayer =>
  [true, false].all fun draconic => weapon duringLayer draconic == some true
#guard currentReaction true == some true
#guard currentReaction false == some true

end FabTest.ReactionLinkHistory
