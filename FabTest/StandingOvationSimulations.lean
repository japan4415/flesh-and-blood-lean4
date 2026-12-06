module

import FabCards.ARD.APS
import FabTest.CruSimulationFixtures
meta import FabCards.ARD.APS
meta import FabTest.CruSimulationFixtures

/-!
# Tests: Standing Ovation grants an on-hit extra turn after three suspense auras left
-/

namespace FabTest.StandingOvationSimulations

open Fab FabTest.CruSimulationFixtures

private def standingOvation := FabCards.ARD.APS.APS_019_B

/-- A suspense aura face as recorded in the public destruction history. -/
private def suspenseAuraFace : CardFace :=
  { name := "Suspense Aura", types := [.action], subtypes := [.aura], keywords := [.suspense] }

private def filler : CardDef :=
  { id := ⟨"ovation-filler"⟩
    front := { name := "Ovation filler", types := [.action], cost := some {} } }

private def act (player : PlayerId) (kind : ActionKind) : Action := ⟨.player player, kind⟩

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[standingOvation, filler]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 20, actionPoints := 2 }

/-- Play Standing Ovation and resolve its conditional on-hit trigger. -/
private def scenario (departures : Nat) : Option (Bool × Nat) := do
  let (s, card) ← placeInHand board payer standingOvation
  let s := { s with destroyedCardsThisTurn := List.replicate departures (payer, suspenseAuraFace) }
  let played ← runActions s [act payer (.playCard card)]
  let hit ← runActions played [act payer .pass, act opponent .pass, act payer .pass,
    act opponent .pass, act opponent .defendDone, act payer .pass, act opponent .pass,
    act payer .pass, act opponent .pass]
  let some _trigger := hit.pendingTriggers.head? | return (false, 0)
  let resolved ← resolveSingleTrigger hit
  let scheduled := resolved.activeEffects.any fun (effect : ContinuousEffect) =>
    effect.op == EffectOp.scheduledExtraTurn
  return (scheduled, resolved.delayedTriggers.length)

#guard scenario 3 == some (true, 1)
#guard scenario 2 == some (false, 0)

end FabTest.StandingOvationSimulations
