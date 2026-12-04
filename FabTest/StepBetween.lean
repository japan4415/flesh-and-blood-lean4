module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.StepBetween

open Fab FabCards FabTest.CruSimulationFixtures

private def between := OMN.OMN_214_R
private def hero : CardDef := {
  id := ⟨"Step Between Hero"⟩, front := {
    name := "Fixture Hero", types := [.hero], life := some 30, intellect := some 4 } }
private def instant : CardDef := {
  id := ⟨"Step Between Instant"⟩, front := {
    name := "Fixture Instant", types := [.instant], cost := some {} } }
private def offTurn : CardDef := {
  id := ⟨"Step Between Off-turn Action"⟩, front := {
    name := "Fixture Off-turn Action", types := [.action], instantTiming := some .offTurn, cost := some {} } }
private def gadget : CardDef := {
  id := ⟨"Step Between Gadget"⟩, front := {
    name := "Fixture Item", types := [.action], subtypes := [.item],
    abilities := [.activated .instant false {} [] none false { body := .prim (.gainLife .controller (.const 1)) }] } }
private def act (p : PlayerId) (kind : ActionKind) : Action := ⟨.player p, kind⟩

private def stepBetween : Option Bool := do
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[between, hero, instant, offTurn, gadget]⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((setup.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 1 }
  let (s, own) ← placeCard s payer .hero hero
  let (s, other) ← placeCard s opponent .hero hero
  let (s, card) ← placeInHand s payer between
  let (s, response) ← placeInHand s opponent instant
  let (s, exception) ← placeInHand s opponent offTurn
  let (s, item) ← placeCard s opponent .permanent gadget
  let shield := Effect.prim (.preventNextDamage .controller (.const 2) .thisTurn (some .physical))
  let (guarded, _) ← (advance 64 { s with
    pending := [.run opponent other false [] [shield], .priority payer 0] } []).toOption
  let announced ← runActions guarded [act payer (.playCard card)]
  let attacking ← runActions announced (passBoth ++ passBoth)
  let reaction ← runActions attacking [act opponent .defendDone]
  let link ← reaction.combat.bind CombatChain.activeLink?
  let attacker ← link.attack
  let activated ← runActions reaction (act payer (.activateAbility attacker 1) :: passBoth)
  let done ← runActions activated (passBoth ++ passBoth)
  return between.wfBool && canPlayCard s opponent response &&
    !canPlayCard announced opponent response && !canPlayCard reaction opponent response &&
    canPlayCard announced opponent exception true &&
    (activationPlan? reaction opponent item 0 none).isNone &&
    (activated.obj? own).any (·.tapped) && (activated.poolOf payer).resources == 0 &&
    linkAttackPower activated link == 5 && done.lifeOf opponent == 25 &&
    deniesCombatPhysicalPrevention activated .physical && !deniesCombatPhysicalPrevention activated .arcane

#guard stepBetween == some true

end FabTest.StepBetween
