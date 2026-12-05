module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.HighSeasGoldkissSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def rum := SEA.SEA_245
private def strike := WTR.WTR_203_R
private def sword := WTR.WTR_115
private def ally := SEA.SEA_074_Y

private def hero (pirate : Bool) : CardDef := {
  id := ⟨"fixture-rum-hero"⟩
  front := {
    name := "Fixture hero", types := [.hero], life := some 30, intellect := some 4
    supertypes := if pirate then [.class_ .pirate] else [.generic] } }

private def instant (name : String) (body : Effect) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.instant], playEffect := some { body } } }

private def revive := instant "Fixture untap hero" (.prim (.untapHero .controller))

private def actionCard : CardDef := {
  id := ⟨"fixture-rum-action-card"⟩
  front := { name := "Fixture non-attack action", types := [.action], cost := some { actionPoints := 1 } } }

private def actionAbility : CardDef :=
  WTR.draftCard {
    id := ⟨"fixture-rum-action-ability"⟩
    front := { name := "Fixture action ability", types := [.equipment], subtypes := [.head] } }
    [.activated .action false { actionPoints := 1 } [] none false { body := .nop }]

private def board (pirate : Bool) (cards : List CardDef := []) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[hero pirate, rum, strike, sword, ally, actionCard, actionAbility, revive] ++ cards⟩
    active := some payer, phase := .actionPhase, turn := 5
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 12 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def prepared (pirate : Bool) : Option (GameState × ObjId) := do
  let (s, heroId) ← placeCard (board pirate) payer .hero (hero pirate)
  let s := createTokens s payer rum.id 1
  let [token] := s.zone (.player payer .permanent) | none
  let paid ← runActions s [act (.activateAbility token 0)]
  if (paid.locate token).isSome || !(paid.obj? heroId).any (·.tapped) then none
  else do
    let resolved ← runActions paid passBoth
    return (resolved, heroId)

private def nextAction (usesAbility : Bool) : Option Bool := do
  let (s, _) ← prepared true
  let (s, spell) ← placeInHand s payer revive
  let (s, card) ← placeInHand s payer actionCard
  let (s, equipment) ← placeCard s payer .head actionAbility
  let withoutAction ← runActions s (act (.playCard spell) :: passBoth)
  let action := act (if usesAbility then .activateAbility equipment 0 else .playCard card)
  let first ← runActions withoutAction (action :: passBoth)
  let second ← runActions first (act (if usesAbility then .playCard card else .activateAbility equipment 0) :: passBoth)
  return (withoutAction.poolOf payer).actionPoints == 4 && (first.poolOf payer).actionPoints == 4 &&
    (second.poolOf payer).actionPoints == 3

#guard [false, true].all fun viaAbility => nextAction viaAbility == some true

private def nextAttack (card : CardDef) (zone : ZoneKind) : Option Bool := do
  let (s, _) ← prepared false
  let (s, attacker) ← placeCard s payer zone card
  let attack := act (if zone == .weapon then .attackWeapon attacker
    else if zone == .permanent then .activateAbility attacker 0 else .playCard attacker)
  let attacking ← runActions s (attack :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return linkHasKeyword attacking link .goAgain &&
    !attacking.activeEffects.any (·.op == .nextActionGoAgain)

#guard nextAttack strike .hand == some true
#guard nextAttack sword .weapon == some true
#guard nextAttack ally .permanent == some true

private def untaps (pirate : Bool) : Option Bool := do
  let (s, heroId) ← prepared pirate
  let (s, spell) ← placeInHand s payer revive
  let afterEffect ← runActions s (act (.playCard spell) :: passBoth)
  let (cleanup, _) ← microStep { s with pending := [.endTurnCleanup payer] }
  let later ← runActions s.finishTurnEffects (act (.playCard spell) :: passBoth)
  return (afterEffect.obj? heroId).any (·.tapped) == !pirate &&
    (cleanup.obj? heroId).any (·.tapped) == !pirate && !(later.obj? heroId).any (·.tapped)

#guard [false, true].all fun pirate => untaps pirate == some true

private def seaLegs : Option Bool := do
  let card := SEA.SEA_187_Y
  let cast := instant "Fixture discard Sea Legs" (.prim (.discardChoice .controller .any (.const 1)))
  let (s, src) ← placeInHand (board true [card, cast]) payer cast
  let (s, _) ← placeInHand s payer card
  let discarding ← runActions s (act (.playCard src) :: passBoth)
  let resolved ← resolveSingleTrigger discarding
  return controlledPermanentCount resolved payer rum.id == 1

#guard seaLegs == some true

end FabTest.HighSeasGoldkissSimulations
