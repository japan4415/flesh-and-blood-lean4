module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.RoilingFissure

open Fab FabCards FabTest.CruSimulationFixtures

private def fissure := HNT.HNT_248_B

private def aura (name : String) (cost : Nat) : CardDef := {
  id := ⟨"Roiling Fissure fixture " ++ name⟩
  front := { name, types := [.action], subtypes := [.aura], cost := some { resources := cost } } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (repeatDestruction : Bool) : Option Bool := do
  let first := aura "Fixture Cost One" 1
  let second := aura "Fixture Other Cost One" 1
  let expensive := aura "Fixture Cost Two" 2
  let s : GameState := {
    config := .ccDuel, cards := ⟨[fissure, first, second, expensive, WTR.WTR_075]⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 2, actionPoints := 1 }
  let (s, own) ← placeCard s payer .permanent first
  let (s, rival) ← placeCard s opponent .permanent second
  let (s, moreExpensive) ← placeCard s opponent .permanent expensive
  let s := createTokens (createTokens s payer WTR.WTR_075.id 1) opponent WTR.WTR_075.id 1
  let (s, spell) ← placeInHand s payer fissure
  let declared ← runActions s [act (.playCard spell)]
  let legal := legalActions declared
  let choosing ← runActions declared (act (.pickVariableResources (some 1)) :: passBoth)
  let .chooseModal _ _ _ _ choices _ :: _ := choosing.pending | none
  let destroyed ← runActions choosing [act (.pickMode 0)]
  let settled ← runActions destroyed [act (.pickMode (if repeatDestruction then 1 else 0))]
  return fissure.wfBool && legal.contains (act (.pickVariableResources (some 1))) &&
    !(legal.contains (act (.pickVariableResources (some 2)))) && choices.length == 2 &&
    !(settled.zone (.player payer .permanent)).contains own &&
    (settled.zone (.player opponent .permanent)).contains rival == !repeatDestruction &&
    (settled.zone (.player opponent .permanent)).contains moreExpensive &&
    controlledPermanentCount settled opponent WTR.WTR_075.id == 1 &&
    controlledPermanentCount settled payer WTR.WTR_075.id == (if repeatDestruction then 0 else 1) &&
    (settled.poolOf payer).resources == 0 && (settled.poolOf payer).actionPoints == 1

#guard scenario true == some true
#guard scenario false == some true

end FabTest.RoilingFissure
