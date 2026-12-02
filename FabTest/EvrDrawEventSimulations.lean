module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrDrawEventSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVR

private def surge : CardDef := FabCards.WTR.WTR_075

private def board (cards : List CardDef) (active : PlayerId := payer) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨surge :: cards⟩, turn := 3, active := some active,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority active 0] }
  ((start.setLife payer 40).setLife opponent 40).setPool active { resources := 6, actionPoints := 3 }

private def seismics (s : GameState) (player : PlayerId) : Nat :=
  (s.zone (.player player .permanent)).countP (fun id => (s.cardDefOf? id).any (·.id == surge.id))

private def drawSpell (instant : Bool) : CardDef :=
  { id := ⟨"Test compound draw effect"⟩
    front := {
      name := "Test compound draw effect"
      types := if instant then [.instant] else [.action]
      cost := some { actionPoints := if instant then 0 else 1 }
      playEffect := some { body := .prim (.draw .controller (.const 3)) } } }

private def filler : CardDef :=
  { id := ⟨"Test card drawn by compound effect"⟩
    front := { name := "Test card drawn by compound effect", types := [.action], subtypes := [.attack], defense := some 3 } }

private def stockDeck (s : GameState) (player : PlayerId) (count : Nat) : Option GameState :=
  (List.range count).foldlM (fun current _ => (placeCard current player .deck filler).map Prod.fst) s

private def bounty (instant : Bool) (count : Nat) : Option Bool := do
  let spell := drawSpell instant
  let (equipped, _) ← placeCard (board [EVR_020, spell, filler]) payer .chest EVR_020
  let (stocked, draw) ← placeInHand equipped payer spell
  let ready ← stockDeck stocked payer count
  let queued ← runActions ready (⟨.player payer, .playCard draw⟩ :: passBoth)
  let actual := min 3 count
  let fires := actual > 0 && !instant
  let finished ← if fires then resolveSingleTrigger queued else some queued
  return queued.pendingTriggers.length == (if fires then 1 else 0) &&
    (finished.zone (.player payer .hand)).length == actual &&
    seismics finished payer == (if fires then actual else 0)

#guard [true, false].all fun instant => [0, 1, 2, 4].all fun count => bounty instant count == some true

private def luck : Option Bool := do
  let (equipped, _) ← placeCard (board [EVR_020, EVR_187_B, filler]) payer .chest EVR_020
  let (brewing, potion) ← placeCard equipped payer .permanent EVR_187_B
  let (holding, _) ← placeInHand brewing payer filler
  let (arsenaled, hidden) ← placeCard holding payer .arsenal filler
  let ready ← stockDeck (updateSingleObject arsenaled hidden (fun card => { card with faceDown := true })) payer 2
  let shuffling ← runActions ready (⟨.player payer, .activateAbility potion 0⟩ :: passBoth)
  let draws ← runActions shuffling [⟨.chance, .shuffleOrder (shuffling.zone (.player payer .deck)).reverse⟩]
  let awarded ← resolveSingleTrigger draws
  return draws.pendingTriggers.length == 1 && (draws.zone (.player payer .hand)).length == 2 &&
    seismics awarded payer == 2

#guard luck == some true

private def valdaDraw (herTurn : Bool) (count : Nat) : Option Bool := do
  let spell := drawSpell true
  let current := if herTurn then payer else opponent
  let (withValda, _) ← placeCard (board [EVR_019, spell, filler] current) payer .hero EVR_019
  let (stocked, draw) ← placeInHand withValda opponent spell
  let ready ← stockDeck stocked opponent count
  let yielding ← if herTurn then runActions ready [⟨.player payer, .pass⟩] else some ready
  let queued ← runActions yielding (⟨.player opponent, .playCard draw⟩ ::
    [⟨.player opponent, .pass⟩, ⟨.player payer, .pass⟩])
  let finished ← if count > 0 then resolveSingleTrigger queued else some queued
  return queued.pendingTriggers.length == (if count == 0 then 0 else 1) &&
    seismics finished payer == min 3 count && seismics finished opponent == 0

#guard [true, false].all fun herTurn => [0, 2, 4].all fun count => valdaDraw herTurn count == some true

private def valdaStart (count : Nat) : Option Bool := do
  let crush := { filler with front := { filler.front with keywords := [.crush] } }
  let (withValda, _) ← placeCard (board [EVR_019, crush]) payer .hero EVR_019
  let (holding, card) ← placeInHand withValda payer crush
  let (holding, other) ← placeInHand holding opponent crush
  let ready := createTokens holding payer surge.id count
  let start := { ready with phase := .startPhase, pending := .startPhaseWork payer :: ready.pending }
  let (queued, _) ← (advance 64 start []).toOption
  let [trigger] ← some queued.pendingTriggers | none
  let applied ← runActions queued [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  return (applied.characteristics card).any (·.keywords.contains .dominate) == (count ≥ 3) &&
    !(applied.characteristics other).any (·.keywords.contains .dominate)

#guard [2, 3, 4].all fun count => valdaStart count == some true

end FabTest.EvrDrawEventSimulations
