module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.SoulbondResolve

open Fab FabCards FabTest.CruSimulationFixtures

private def strike : CardDef := {
  id := ⟨"Soulbond Resolve fixture attack"⟩
  front := {
    name := "Fixture Strike", types := [.action], subtypes := [.attack], power := some 3
    cost := some { actionPoints := 1 } } }

private def fuel : CardDef := {
  id := ⟨"Soulbond Resolve fixture fuel"⟩
  front := { name := "Fixture Fuel", types := [.instant] } }

private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def scenario (charge : Bool) (alreadyProposed : Option Bool) : Option Bool := do
  let card := DTD.DTD_047
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, strike, fuel]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 1 }
  let ward : ReplacementEffect := {
    id := 50, source := ⟨99⟩, controller := opponent, stage := .prevention, action := .fixedPrevent 1 }
  let s := match alreadyProposed with
    | none => (applyDamageWithPrevention s opponent .arcane 0).1
    | some prevented =>
      let ready := if prevented then { s with activeReplacements := [ward] } else s
      { (applyDamageWithPrevention ready opponent .arcane 1).1 with activeReplacements := [] }
  let (s, held) ← placeInHand s opponent fuel
  let (s, armor) ← placeCard s opponent .chest card
  let (s, attacking) ← placeInHand s payer strike
  let entered ← runActions s (⟨.player payer, .playCard attacking⟩ :: passBoth ++ passBoth)
  let defended ← runActions entered [defend (.defendCard armor), defend .defendDone]
  let choosing ← resolveSingleTrigger defended
  let choices := (if charge then [defend (.pickShuffleCard (some held))] else []) ++ [defend (.pickShuffleCard none)]
  let settled ← runActions choosing choices
  let hit ← runActions settled (passBoth ++ passBoth)
  let second := (applyDamageWithPrevention hit opponent .arcane 2).1
  let damagePrevented := charge && alreadyProposed.isNone
  return card.wfBool && settled.chargedThisTurn.contains opponent == charge &&
    (settled.zone (.player opponent .soul)).length == (if charge then 1 else 0) &&
    hit.lifeOf opponent == s.lifeOf opponent - (if damagePrevented then 0 else 1) &&
    hit.heroesWithDamageProposedThisTurn.contains opponent &&
    second.lifeOf opponent == hit.lifeOf opponent - 2

#guard scenario true none == some true
#guard scenario false none == some true
#guard scenario true (some false) == some true
#guard scenario true (some true) == some true

end FabTest.SoulbondResolve
