module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.ShiftingWinds

open Fab FabCards FabTest.CruSimulationFixtures

private def chi : CardDef := {
  id := ⟨"Shifting Winds Chi Fixture"⟩, front :=
    { name := "Inner Chi", types := [.resource], subtypes := [.chi], pitch := some 3, pitchAsset := .chi } }

private def nameCard (name : String) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], supertypes := [.generic] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def playWinds (pitch : Bool) : Option GameState := do
  let s : GameState := {
    config := .ccDuel (banList := { banned := ["Banned Fixture"] })
    cards := ⟨[MST.MST_052_B, DYN.DYN_065, chi, nameCard "Named Fixture", nameCard "Banned Fixture"]⟩
    active := some payer, phase := .actionPhase, turn := 3, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer {
    actionPoints := 1, resources := if pitch then 0 else 1 }
  let (s, winds) ← placeInHand s payer MST.MST_052_B
  let (s, energy) ← if pitch then (placeInHand s payer chi).map (fun (state, id) => (state, some id))
    else some (s, none)
  runActions s (act (.playCard winds) :: (energy.toList.map (fun id => act (.pitchCard id))) ++ passBoth)

private def nameTiger (s : GameState) (tiger : ObjId) : Option (GameState × Bool) := do
  let paid ← runActions s [act (.playCard tiger)]
  let choosing ← resolveSingleTrigger paid
  let .chooseModal _ _ _ _ choices :: _ := choosing.pending | none
  let reads (name : String) : Effect → Bool
    | .prim (.modifyCardsByName (.namePlayedCard ..) (some offered)) => name == offered
    | _ => false
  let index ← choices.findIdx? (reads "Named Fixture")
  let chosen ← runActions choosing [act (.pickMode index)]
  let attacking ← runActions chosen (passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let legal := !(choices.any (reads "Banned Fixture"))
  let names := attacking.linkAttackNames link
  let resolution ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth ++ passBoth)
  return (resolution, legal && names.contains "Named Fixture" && names.contains "Crouching Tiger")

private def scenario : Option Bool := do
  let withoutChi ← playWinds false
  let withChi ← playWinds true
  let [first, second] := withChi.zone (.player payer .hand) | none
  let (afterFirst, firstNamed) ← nameTiger withChi first
  let (afterSecond, secondNamed) ← nameTiger afterFirst second
  let trimmed ← (microStep { afterSecond with pending := [.endTurnCleanup payer] }).map Prod.fst
  return MST.MST_052_B.wfBool && (withoutChi.zone (.player payer .hand)).isEmpty &&
    (withChi.poolOf payer).actionPoints == 1 &&
    firstNamed && secondNamed &&
    afterSecond.delayedTriggers.length == 1 && trimmed.delayedTriggers.isEmpty

#guard scenario == some true

end FabTest.ShiftingWinds
