module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.Hurl

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef := {
  id := ⟨"Hurl fixture hero"⟩
  front := { name := "Fixture Hero", types := [.hero] } }

private def dagger : CardDef := {
  id := ⟨"Hurl fixture dagger"⟩
  front := { name := "Fixture Dagger", types := [.weapon], subtypes := [.dagger, .oneHanded], power := some 1 } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (card : CardDef) (pay hasDagger prevented ownHero : Bool) : Option Bool := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[hero, dagger, card]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 1, resources := 1 }
  let (s, _) ← placeCard s payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  let (s, opposingDagger) ← placeCard s opponent .weapon dagger
  let (s, throwing) ← if hasDagger then placeCard s payer .weapon dagger else some (s, opposingDagger)
  let (s, cast) ← placeInHand s payer card
  let attacked ← runActions s ([act (.playCard cast), act (.pickMay pay)] ++ passBoth)
  if !pay || !hasDagger then
    return card.wfBool && attacked.pendingTriggers.isEmpty && attacked.locate throwing == s.locate throwing &&
      (attacked.poolOf payer).resources == (if pay then 0 else 1)
  let [trigger] := attacked.pendingTriggers | none
  let victim := if ownHero then payer else opponent
  let shield : ReplacementEffect := {
    id := 50, source := ⟨99⟩, controller := victim, stage := .prevention, action := .fixedPrevent 1 }
  let attacked := if prevented then { attacked with activeReplacements := [shield] } else attacked
  let ordering ← runActions attacked [act (.pickTriggerStart payer)]
  let legal := legalActions ordering
  let select := act (.pickTrigger trigger.id (some victim) (some throwing))
  let layer ← runActions ordering [select, act .pass]
  let (resolved, events) ← (step 64 layer ⟨.player opponent, .pass⟩).toOption
  let link ← resolved.combat.bind CombatChain.activeLink?
  return card.wfBool && legal.contains select &&
    !(legal.contains (act (.pickTrigger trigger.id (some victim) (some opposingDagger)))) &&
    events.contains (.destroyed throwing) && (resolved.locate throwing).isNone &&
    (events.contains (.flickedDaggerHit payer victim throwing)) == !prevented &&
    resolved.lifeOf victim == (if prevented then 25 else 24) &&
    link.didHit == !prevented && !link.hit && linkHasKeyword resolved link .goAgain

#guard [OUT.OUT_148_R, OUT.OUT_149_Y, OUT.OUT_150_B].all fun card =>
  scenario card true true false false == some true &&
    scenario card false true false false == some true &&
    scenario card true false false false == some true &&
    scenario card true true true false == some true &&
    scenario card true true false true == some true

end FabTest.Hurl
