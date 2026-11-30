module

import FabTest.CruSimulationFixtures
import FabCards.ThroughEvr
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughEvr

namespace FabTest.EvrDiceSimulations

open Fab FabTest.CruSimulationFixtures

private def played (count : Nat) : Option GameState := do
  let card ← FabCards.throughEvrDB.find? ⟨"EVR_003_B"⟩
  let board : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[card]⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let start := ((board.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  (List.replicate count card).foldlM (fun state c => do
    let (withCard, id) ← placeInHand state payer c
    runActions withCard (⟨.player payer, .playCard id⟩ :: passBoth)) start

private def roll (state : GameState) (roller : PlayerId) (samples : List Nat) : Option (Bool × Nat × Nat) := do
  let origin := ObjId.mk 0
  let bindVar := VarId.mk 0
  let effect := Effect.rollDie6 bindVar
    (.cons 5 6 (.prim (.gainAP .controller (.const 1))) .nil)
    (.prim (.gainResource .controller (.varVal bindVar)))
  let (waiting, _) ← (advance 64 { state with pending := [.run roller origin false [] [effect]] } []).toOption
  let result ← runActions waiting (samples.map (fun n => ⟨.chance, .die6Roll n⟩))
  let pending := result.pending.any (fun frame => match frame with | .chanceDie6 .. => true | _ => false)
  return (pending, (result.poolOf roller).resources, (result.poolOf roller).actionPoints)

-- EVR003 stacks by adding one roll per copy. Only the retained value
-- reaches the original branch and continuation.
private def readyToRoll : Option Bool := do
  let normal ← played 0
  let enhanced ← played 1
  let doubled ← played 2
  let a ← roll normal payer [3]
  let b ← roll enhanced payer [2]
  let c ← roll enhanced payer [5, 2]
  let d ← roll enhanced payer [2, 5]
  let e ← roll doubled payer [2, 5, 6]
  let tied ← roll doubled payer [4, 4, 1]
  let other ← roll doubled opponent [2]
  let expired ← roll doubled.finishTurnEffects payer [2]
  return a == (false, 3, 1) && b == (true, 0, 1) &&
    c == (false, 5, 2) && d == c && e == (false, 6, 2) && tied == (false, 4, 1) &&
    other == (false, 2, 0) && expired == (false, 2, 1)

#guard readyToRoll == some true

end FabTest.EvrDiceSimulations
