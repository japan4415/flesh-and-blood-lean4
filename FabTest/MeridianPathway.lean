module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.MeridianPathway

open Fab FabCards.MST FabTest.CruSimulationFixtures

private def chi : CardDef :=
  { id := ⟨"Pathway fixture Chi"⟩, front :=
    { name := "Inner Chi", types := [.resource], subtypes := [.chi], pitch := some 3, pitchAsset := .chi } }

private def aura : CardDef :=
  { id := ⟨"Pathway fixture Aura"⟩, front :=
    { name := "Fixture Aura", types := [.action], subtypes := [.aura],
      cost := some { actionPoints := 1 }, keywords := [.goAgain] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def activate (pitch acceptWard : Bool) : Option Bool := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[MST_027, chi, aura]⟩, active := some payer
    phase := .actionPhase, turn := 4, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((s.setLife payer 20).setLife opponent 20).setPool payer { chi := if pitch then 0 else 3 }
  let (s, boots) ← placeCard s payer .legs MST_027
  let (s, chiCard) ← placeInHand s payer chi
  let (s, first) ← placeInHand s payer aura
  let (s, second) ← placeInHand s payer aura
  let paid ← runActions s (act (.activateAbility boots 0 none none) ::
    if pitch then [act (.pitchCard chiCard)] else [])
  let ward ← if pitch then do
      let offered ← resolveSingleTrigger paid
      runActions offered [act (.pickMay acceptWard)]
    else some paid
  let granted := pitch && acceptWard
  let damaged := if granted then (applyDamageWithPrevention ward payer .physical 5).1 else ward
  let resolved ← runActions damaged passBoth
  let firstAura := act (.playCard first true)
  let secondAura := act (.playCard second true)
  let afterFirst ← runActions resolved (firstAura :: passBoth)
  let afterSecond ← runActions afterFirst (secondAura :: passBoth)
  let hasWard (state : GameState) := (state.characteristics boots).any (·.keywords.contains (.ward 3))
  return !hasWard s && hasWard ward == granted &&
    (paid.pendingTriggers.length == 1) == pitch &&
    (damaged.zone (.player payer .legs)).isEmpty == granted &&
    damaged.lifeOf payer == (if granted then 18 else 20) &&
    (resolved.poolOf payer).chi == 0 && (resolved.poolOf payer).actionPoints == 0 &&
    !(legalActions s).contains firstAura && (legalActions resolved).contains firstAura &&
    (legalActions afterFirst).contains secondAura && (afterSecond.poolOf payer).actionPoints == 2 &&
    (afterSecond.zone (.player payer .permanent)).length == 2

#guard MST_027.wfBool
#guard activate false false == some true
#guard activate true false == some true
#guard activate true true == some true

end FabTest.MeridianPathway
