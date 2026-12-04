module

import FabCards.EVO
import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.TeklovossenHeroes

open Fab FabCards FabTest.CruSimulationFixtures

private def item : CardDef := {
  id := ⟨"Teklovossen fixture item"⟩,
  front := { name := "Test Item", types := [.action], subtypes := [.item], cost := some { actionPoints := 1 } } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def drawOnInstant (hero : CardDef) (asInstant fromBanished : Bool) : Option Bool := do
  let gear := EVO.EVO_042_R
  let base := TCC.TCC_003
  let s : GameState := {
    config := .ccDuel, cards := ⟨[hero, gear, base, item]⟩,
    turn := 4, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 6 }
  let (s, provider) ← placeCard s payer .hero hero
  let (s, _) ← placeCard s payer .head base
  let (s, _) ← placeCard s payer .deck item
  let (s, unqualified) ← placeCard s payer .banished item
  let (s, target) ← placeCard s payer (if fromBanished then .banished else .hand) gear
  let ability ← (legalActions s).find? fun action =>
    match action.kind with
    | .activateAbility source _ _ _ => source == provider
    | _ => false
  let allowedFromBanishment := (legalActions s).contains (act (.playCard target)) &&
    !(legalActions s).contains (act (.playCard unqualified))
  let prepared ← runActions s (ability :: passBoth)
  let paid ← runActions prepared [act (.playCard target asInstant)]
  let afterDraw ← if asInstant then resolveSingleTrigger paid else some paid
  return hero.wfBool && allowedFromBanishment && !(legalActions s).contains (act (.playCard target true)) &&
    !(legalActions prepared).contains ability && (prepared.poolOf payer).resources == 3 &&
    (paid.poolOf payer).actionPoints == (if asInstant then 1 else 0) &&
    (paid.poolOf payer).resources == 1 && (paid.zone (.player payer .deck)).length == 1 &&
    paid.pendingTriggers.length == (if asInstant then 1 else 0) &&
    (afterDraw.zone (.player payer .deck)).length == (if asInstant then 0 else 1)

#guard drawOnInstant EVO.EVO_007 true true == some true
#guard drawOnInstant EVO.EVO_008 true false == some true
#guard drawOnInstant EVO.EVO_008 false true == some true

end FabTest.TeklovossenHeroes
