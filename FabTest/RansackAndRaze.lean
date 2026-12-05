module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.RansackAndRaze

open Fab FabCards FabTest.CruSimulationFixtures

private def spell := PEN.PEN_327_B

private def landmark (name : String) (cost : Nat) : CardDef := {
  id := ⟨name⟩
  front := {
    name, types := [.action], subtypes := [.landmark], cost := some { actionPoints := 1, resources := cost } } }

private def free := landmark "Zero-Cost Landmark" 0
private def cheap := landmark "Two-Cost Landmark" 2
private def decoy (cost : Nat) : CardDef :=
  let card := landmark (if cost == 0 then "Zero-Cost Item" else "Two-Cost Item") cost
  { card with front := { card.front with subtypes := [.item] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[spell, free, cheap, decoy 0, decoy 2, DYN.DYN_243]⟩, active := some payer
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def choose (x : Nat) := act (.pickVariableResources (some x))
private def target (id : ObjId) := act (.pickObjectTarget id)

private def scenario (zero gone : Bool) : Option Bool := do
  let (s, source) ← placeInHand board payer spell
  let x := if zero then 0 else 2
  let (s, exact) ← placeCard s opponent .permanent (if zero then free else cheap)
  let (s, other) ← placeCard s opponent .permanent (decoy x)
  let announcing ← runActions s [act (.playCard source)]
  let amounts := legalActions announcing
  let picking ← runActions announcing [choose x]
  let eligible := legalActions picking
  let ready ← runActions picking [target exact]
  let before := if gone then (destroyObject ready exact).1 else ready
  let finished ← runActions before passBoth
  let gold := (finished.zone (.player payer .permanent)).filter fun id =>
    (finished.cardDefOf? id).any (·.id == DYN.DYN_243.id)
  return spell.wfBool && amounts.contains (choose x) &&
    !(amounts.contains (choose (if zero then 2 else 0))) && !(amounts.contains (choose 1)) &&
    eligible.contains (target exact) && !(eligible.contains (target other)) &&
    finished.locate exact == none && finished.locate other == some (.player opponent .permanent) &&
    gold.length == x && (finished.poolOf payer).resources == 3 - x &&
    (finished.poolOf payer).actionPoints == 1

#guard scenario false false == some true
#guard scenario false true == some true
#guard scenario true false == some true

end FabTest.RansackAndRaze
