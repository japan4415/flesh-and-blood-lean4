module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.GauntletOfSwordAndSorcery

open Fab FabCards FabTest.CruSimulationFixtures

private def gauntlet := OMN.OMN_086
private def hero : CardDef := {
  id := ⟨"Gauntlet Hero"⟩, front := {
    name := "Fixture Hero", types := [.hero], life := some 30, intellect := some 4 } }
private def attack : CardDef := {
  id := ⟨"Gauntlet Attack"⟩, front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 4,
    cost := some { actionPoints := 1 } } }
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def gauntletOutcome (prevent : Bool) : Option Bool := do
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[gauntlet, hero, attack]⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((setup.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 2 }
  let (s, ownHero) ← placeCard s payer .hero hero
  let (s, target) ← placeCard s opponent .hero hero
  let (s, gear) ← placeCard s payer .arms gauntlet
  let (s, card) ← placeInHand s payer attack
  let amplify := Effect.prim (.amp .controller 1)
  let shield := Effect.prim (.preventNextDamage (.seated opponent) (.const 1) .thisTurn (some .arcane))
  let (s, _) ← (advance 64 {
    s with pending := [.run payer gear false [] [if prevent then shield else amplify], .priority payer 0] } []).toOption
  let paid ← runActions s [act (.activateAbility gear 0)]
  let ready ← runActions paid passBoth
  let entering ← runActions ready (act (.playCard card) :: passBoth)
  let [trigger] := entering.pendingTriggers | none
  let choosing ← runActions entering [act (.pickTriggerStart payer)]
  let select (who : ObjId) := act (.pickTrigger trigger.id none (some who))
  let stacked ← runActions choosing [select target]
  let done ← runActions stacked passBoth
  let link ← done.combat.bind CombatChain.activeLink?
  return gauntlet.wfBool && (paid.obj? ownHero).any (·.tapped) && (paid.obj? gear).any (·.tapped) &&
    (paid.poolOf payer).resources == 0 && (ready.poolOf payer).actionPoints == 1 &&
    (legalActions choosing).contains (select target) && !(legalActions choosing).contains (select ownHero) &&
    done.lifeOf opponent == (if prevent then 30 else 28) &&
    linkAttackPower done link == (if prevent then 4 else 5)

#guard gauntletOutcome true == some true
#guard gauntletOutcome false == some true

end FabTest.GauntletOfSwordAndSorcery
