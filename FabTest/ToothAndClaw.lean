module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.ToothAndClaw

open Fab FabCards FabTest.CruSimulationFixtures

private def tiger := DYN.DYN_065

private def fill : CardDef :=
  { id := ⟨"Tooth and Claw filler"⟩, front := { name := "Fixture Card", types := [.action] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def reveal (count : Nat) : Option Bool := do
  let attack := MST.MST_051_R
  let s : GameState := {
    config := .ccDuel, cards := ⟨[attack, tiger, fill]⟩, active := some payer
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }
  let (s, _) ← placeCard s payer .deck fill
  let (s, other) ← placeInHand s payer fill
  let s ← (List.range 4).foldlM (fun state _ => (placeInHand state payer tiger).map Prod.fst) s
  let tigers := (s.zone (.player payer .hand)).filter (· != other)
  let (s, played) ← placeInHand s payer attack
  let attacked ← runActions s (act (.playCard played) :: passBoth)
  let choosing ← resolveSingleTrigger attacked
  let offers := legalFrameActions choosing
  let pick id := act (.pickShuffleCard id)
  let confirmed ← runActions choosing ((tigers.take count).map (pick ∘ some))
  let (finished, events) ← (step 64 confirmed (pick none)).toOption
  let link ← finished.combat.bind CombatChain.activeLink?
  let revealed := events.countP fun
    | .revealed owner id card => owner == payer && (tigers.take count).contains id && card == tiger.id
    | _ => false
  return offers.contains (pick none) && !(offers.contains (pick (some other))) &&
    tigers.all (fun id => offers.contains (pick (some id))) &&
    revealed == count &&
    (finished.zone (.player payer .hand)).length == (if count ≥ 3 then 6 else 5) &&
    linkAttackPower finished link == (if count ≥ 2 then 5 else 4) &&
    linkHasKeyword finished link .goAgain == (count ≥ 1)

#guard MST.MST_051_R.wfBool
#guard ([0, 1, 2, 3, 4] : List Nat).all (fun count => reveal count == some true)

end FabTest.ToothAndClaw
