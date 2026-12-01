module

import FabCards.DTD
import FabCards.HVY
import FabCards.PEN
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.HVY
meta import FabCards.PEN
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.IntimidationFollowupSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def filler : CardDef := {
  id := ⟨"intimidation-fixture-card"⟩
  front := { name := "Fixture card", types := [.action] }
}

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, filler]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 4, resources := 12 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def opponentHistory (card : CardDef) (target : PlayerId) : Option Bool := do
  let state := board card
  let state := (execPrim state payer ⟨0⟩ [] (.intimidate (.seated target))).1
  let (state, id) ← placeInHand state payer card
  let resolved ← runActions state (play id :: passBoth ++ passBoth)
  let link ← resolved.combat.bind CombatChain.activeLink?
  return linkHasKeyword resolved link .goAgain

#guard [PEN.PEN_009_R, PEN.PEN_010_Y, PEN.PEN_011_B].all fun card =>
  opponentHistory card opponent == some true && opponentHistory card payer == some false

private def challenge (theirCards : Nat) : Option Bool := do
  let (state, id) ← placeInHand (board PEN.PEN_007_Y) payer PEN.PEN_007_Y
  let (state, _) ← placeCard state payer .deck filler
  let (state, _) ← placeInHand state payer filler
  let state ← (List.range theirCards).foldlM
    (fun s _ => (placeInHand s opponent filler).map Prod.fst) state
  let resolution ← runActions state ([play id, ⟨.player payer, .pickHeroTarget opponent⟩] ++ passBoth)
  let finished ← match resolution.pending with
    | .chanceShuffle zone :: _ => runActions resolution [⟨.chance, .shuffleOrder (resolution.zone zone)⟩]
    | _ => some resolution
  return (finished.zone (.player payer .hand)).length == (if theirCards > 2 then 2 else 1) &&
    (finished.zone (.player opponent .banished)).length == min theirCards 1

#guard challenge 3 == some true
#guard challenge 2 == some true
#guard challenge 0 == some true

private def noMercy : Option Bool := do
  let card := HVY.HVY_013_R
  let (s, id) ← placeInHand (board card) payer card
  let (s, _) ← placeInHand s opponent filler
  let attacked ← runActions s (play id :: passBoth)
  let [trigger] := attacked.pendingTriggers | none
  let hit ← runActions attacked ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth ++ passBoth)
  let link ← hit.combat.bind CombatChain.activeLink?
  return linkAttackPower hit link == (card.front.power.getD 0).toNat + 3 &&
    (hit.zone (.player opponent .hand)).isEmpty &&
    hit.intimidatedOpponentsThisTurn.contains payer

#guard noMercy == some true

end FabTest.IntimidationFollowupSimulations
