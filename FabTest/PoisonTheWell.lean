module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.PoisonTheWell

open Fab FabCards FabTest.CruSimulationFixtures

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[DTD.DTD_231_B]⟩
    active := some payer, turnOrder := [payer, opponent], turn := 3, phase := .actionPhase
    pending := [.priority payer 0] }
  (s.setLife payer 20).setLife opponent 20

private def runGain (s : GameState) (recipient : PlayerId) (amount : Int) :
    Option (GameState × List Event) :=
  let instruction := Effect.prim (.gainLife (.seated recipient) (.const amount))
  let pending := Frame.run payer ⟨0⟩ false [] [instruction] :: s.pending
  (advance 64 { s with pending } []).toOption

private def replacementCount (s : GameState) : Nat :=
  s.activeEffects.countP (·.op == .replaceNextLifeGainWithLoss)

private def playPoison : Option GameState := do
  let (s, poison) ← placeInHand board payer DTD.DTD_231_B
  runActions s (⟨.player payer, .playCard poison⟩ :: passBoth)

private def scenario (recipient : PlayerId) : Option Bool := do
  let installed ← playPoison
  let modified := installed.setLife recipient 22
  let (zero, zeroEvents) ← runGain modified recipient 0
  let (replaced, lossEvents) ← runGain zero recipient 3
  let (healed, gainEvents) ← runGain replaced recipient 2
  let (expired, _) ← runGain installed.finishTurnEffects recipient 2
  return DTD.DTD_231_B.wfBool && replacementCount installed == 1 && replacementCount zero == 1 &&
    zeroEvents.isEmpty && replaced.lifeOf recipient == 19 &&
    lossEvents.contains (.lifeLost recipient 3) && !lossEvents.contains (.lifeGained recipient 3) &&
    replaced.lifeGainsThisTurn.isEmpty && replacementCount replaced == 0 &&
    healed.lifeOf recipient == 21 && gainEvents.contains (.lifeGained recipient 2) &&
    expired.lifeOf recipient == 22

private def simultaneous : Option Bool := do
  let install := Prim.lifeGainEffect .installLossReplacement
  let first := (execPrim board payer ⟨10⟩ [] install).1
  let second := (execPrim first opponent ⟨11⟩ [] install).1
  let state := (execPrim second opponent ⟨12⟩ [] install).1
  let (selecting, _) ← runGain state payer 3
  let selected ← runActions selecting [⟨.player payer, .pickMode 1⟩]
  let replaced ← runActions selected [⟨.player opponent, .pickMode 1⟩]
  let remaining := replaced.activeEffects.map (·.source)
  return (legalActions selecting).contains ⟨.player payer, .pickMode 1⟩ &&
    (legalActions selected).contains ⟨.player opponent, .pickMode 1⟩ &&
    replaced.lifeOf payer == 17 && replacementCount replaced == 2 && remaining == [⟨10⟩, ⟨11⟩]

#guard scenario payer == some true
#guard scenario opponent == some true
#guard simultaneous == some true

end FabTest.PoisonTheWell
