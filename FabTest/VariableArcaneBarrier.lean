module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.VariableArcaneBarrier

open Fab FabCards FabTest.CruSimulationFixtures

private def sigil := OMN.OMN_201_B

private def blue : CardDef :=
  { id := ⟨"Variable Arcane Barrier test pitch"⟩
    front := { name := "Variable Arcane Barrier test pitch", types := [.action], pitch := some 3 } }

private def fixed : CardDef :=
  { id := ⟨"Variable Arcane Barrier test gear"⟩
    front := {
      name := "Variable Arcane Barrier test gear", types := [.equipment], subtypes := [.head],
      keywords := [.arcaneBarrier 1] } }

private def board (pool : Nat) (cards : List CardDef := []) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨sigil :: blue :: fixed :: cards⟩, active := some opponent,
    turn := 3, phase := .actionPhase, turnOrder := [opponent, payer], pending := [.priority opponent 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := pool, actionPoints := 2 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def counter (choice : Option Nat) : Action := act (.pickReplacement choice)

private def damage (s : GameState) (kind : DamageKind) (amount : Nat) : Option GameState := do
  let deal := Frame.run opponent ⟨0⟩ false [] [.prim (.dealDamage kind (.seated payer) (.const (Int.ofNat amount)))]
  return (← (advance 64 { s with pending := deal :: s.pending } []).toOption).1

private def sigilBarrier (s : GameState) : Option ReplacementEffect :=
  (arcaneBarrierEffects s payer).find? (·.action == .variableArcaneBarrierPrevent)

private def paid (choice : Option Nat) : Option Bool := do
  let (s, aura) ← placeCard (board 3) payer .permanent sigil
  let opening ← damage s .arcane 2
  let effect ← sigilBarrier s
  let selected ← runActions opening [counter (choice.map (fun _ => effect.id))]
  let final ← match choice with
    | none => some selected
    | some amount => runActions selected [counter (some amount)]
  let paid := choice.getD 0
  return sigil.wfBool && (opening.lifeOf payer == 40) &&
    (choice.isNone || ((legalActions selected).contains (counter (some 0)) &&
      (legalActions selected).contains (counter (some 3)) &&
      !(legalActions selected).contains (counter (some 4)) &&
      !(legalActions selected).contains (counter none))) &&
    final.lifeOf payer == 40 - Int.ofNat (2 - paid) && (final.poolOf payer).resources == 3 - paid &&
    (final.locate aura).isSome && (final.pending.head?) == some (.priority opponent 0)

#guard [none, some 0, some 1, some 2, some 3].all fun choice => paid choice == some true

private def fromPitch : Option Bool := do
  let (s, _) ← placeCard (board 0) payer .permanent sigil
  let (s, payment) ← placeInHand s payer blue
  let opening ← damage s .arcane 2
  let effect ← sigilBarrier s
  let paying ← runActions opening [counter (some effect.id), counter (some 2)]
  let done ← runActions paying [act (.pitchCard payment)]
  return (paying.pending.head?) == some (.choosePreventionPitch payer) && done.lifeOf payer == 40 &&
    (done.poolOf payer).resources == 1 && (done.zone (.player payer .pitch)).length == 1

#guard fromPitch == some true

private def together : Option Bool := do
  let (s, aura) ← placeCard (board 4) payer .permanent sigil
  let (s, helmet) ← placeCard s payer .head fixed
  let offered ← damage s .arcane 3
  let barriers := arcaneBarrierEffects s payer
  let sigilEffect ← barriers.find? (·.source == aura)
  let fixedEffect ← barriers.find? (·.source == helmet)
  let afterFirst ← runActions offered [counter (some sigilEffect.id), counter (some 1)]
  let done ← runActions afterFirst [counter (some fixedEffect.id)]
  let physical ← damage s .physical 1
  return !(legalActions afterFirst).contains (counter (some sigilEffect.id)) &&
    done.lifeOf payer == 39 && (done.poolOf payer).resources == 2 && physical.lifeOf payer == 39 &&
    (physical.poolOf payer).resources == 4 && (done.locate aura).isSome && (done.locate helmet).isSome

#guard together == some true

private def expires : Option Bool := do
  let (s, aura) ← placeCard (board 3) payer .permanent sigil
  let (wait, _) ← (advance 64 { s with pending := [.actionPhaseStart opponent] } []).toOption
  let ready := { wait with active := some payer, pending := [.actionPhaseStart payer] }
  let (next, _) ← (advance 64 ready []).toOption
  let done ← resolveSingleTrigger next
  return (wait.locate aura).isSome && (done.locate aura).isNone && (sigilBarrier done).isNone

#guard expires == some true

end FabTest.VariableArcaneBarrier
