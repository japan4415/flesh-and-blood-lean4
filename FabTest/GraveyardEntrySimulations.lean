module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.GraveyardEntrySimulations

open Fab FabTest.CruSimulationFixtures

private def regular := FabCards.WTR.WTR_203_R

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, active := some payer, turn := 4, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0],
      cards := ⟨[regular, card]⟩ }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 8, actionPoints := 1 }

private def resolveGraveTrigger (s : GameState) (p : PlayerId) (expected : Nat) : Option Bool := do
  let [trigger] ← some s.pendingTriggers | none
  let finished ← runActions s ([⟨.player payer, .pickTriggerStart p⟩,
    ⟨.player p, .pickTrigger trigger.id⟩] ++ passBoth)
  return trigger.controller == p && s.locate trigger.source == some (.player p .graveyard) &&
    finished.lifeOf p == s.lifeOf p + Int.ofNat expected && finished.pendingTriggers.isEmpty &&
    finished.physIds == s.physIds

private def fromDiscard (card : CardDef) (count : Nat) : Option Bool := do
  let (s, id) ← placeInHand (board card) payer card
  let src : ObjId := ⟨0⟩
  let s := { s with pending :=
    [.run payer src false [] [.prim (.discardHandPrefix 1)], .flushTriggers, .priority payer 0] }
  let (discarded, events) ← microStep s
  if !(events.any fun
    | .moved old _ (.player owner .hand) (.player dest .graveyard) => old == id && owner == payer && dest == payer
    | _ => false) then none else
    let (waiting, _) ← (advance 64 discarded []).toOption
    resolveGraveTrigger waiting payer count

private def fromStack : Option Bool := do
  let base := FabCards.SEA.SEA_214_B
  let fixture := { base with id := ⟨"graveyard-entry-test-instant"⟩, front :=
    { base.front with types := [.instant], subtypes := [], cost := some {} } }
  let (s, id) ← placeInHand (board fixture) payer fixture
  let finished ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  resolveGraveTrigger finished payer 1

private def fromAttack (card : CardDef) : Option Bool := do
  let (s, id) ← placeInHand (board card) payer card
  let defending ← runActions s (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))
  let finished ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))
  resolveGraveTrigger finished payer 1

private def fromDefense (card : CardDef) (count : Nat) : Option Bool := do
  let (s, attackId) ← placeInHand (board card) payer regular
  let (s, blocker) ← placeInHand s opponent card
  let defended ← runActions s ([⟨.player payer, .playCard attackId⟩] ++ passBoth ++ passBoth ++
    [⟨.player opponent, .defendCard blocker⟩, ⟨.player opponent, .defendDone⟩])
  let closing ← runActions defended (passBoth ++ passBoth ++ passBoth ++ passBoth)
  resolveGraveTrigger closing opponent count

#guard fromStack == some true
#guard fromDiscard FabCards.SEA.SEA_212_R 3 == some true
#guard fromDiscard FabCards.SEA.SEA_213_Y 2 == some true
#guard fromDiscard FabCards.SEA.SEA_214_B 1 == some true
#guard fromDefense FabCards.SEA.SEA_212_R 3 == some true
#guard [FabCards.SEA.SEA_226_R, FabCards.SEA.SEA_227_Y, FabCards.SEA.SEA_228_B].all fun card =>
  fromAttack card == some true

end FabTest.GraveyardEntrySimulations
