module

import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.TccCivicEquipmentSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.TCC

private def third : PlayerId := ⟨2⟩
private def seats : List PlayerId := [payer, opponent, third]
private def passes : List Action := seats.map fun player => ⟨.player player, .pass⟩

private def attack : CardDef :=
  { id := ⟨"Test attack for the Civic equipment"⟩
    front :=
      { name := "Test attack for the Civic equipment", types := [.action], subtypes := [.attack],
        power := some 5, defense := some 3, cost := some { actionPoints := 1 } } }

private def prepare (card : CardDef) (slot : ZoneKind) (extra : List CardDef) :
    Option (GameState × PendingTrigger) := do
  let board : GameState :=
    { config := { format := .upf, mode := .upf 3 }, active := some payer, cards := ⟨card :: attack :: extra⟩,
      turnOrder := seats, turn := 4, phase := .actionPhase, pending := [.priority payer 0] }
  let state := (seats.foldl (fun s p => s.setLife p 25) board).setPool payer { actionPoints := 1 }
  let (s, id) ← placeInHand state payer attack
  let (s, equipment) ← placeCard s opponent slot card
  let (s, _) ← placeCard s third .deck attack
  let defending ← runActions s ([⟨.player payer, .playCard id⟩, ⟨.player payer, .pickHeroTarget opponent⟩] ++
    passes ++ passes)
  let queued ← runActions defending [⟨.player opponent, .defendCard equipment⟩, ⟨.player opponent, .defendDone⟩]
  let [trigger] := queued.pendingTriggers | none
  let choose ← runActions queued [⟨.player payer, .pickTriggerStart opponent⟩]
  return (choose, trigger)

private def peak (targetLeaves : Bool) : Option Bool := do
  let (choosing, trigger) ← prepare TCC_030 .head []
  let choose (p : PlayerId) : Action := ⟨.player opponent, .pickTrigger trigger.id (some p)⟩
  let (stacked, events) ← (step 64 choosing (choose third)).toOption
  let [layer] := stacked.zone .stack | none
  let state := if targetLeaves then { stacked.setLife third 0 with turnOrder := [payer, opponent] } else stacked
  let done ← runActions state (if targetLeaves then passBoth else passes)
  return !(legalActions choosing).contains (choose opponent) &&
    (legalActions choosing).contains (choose payer) &&
    events.contains (.targetedHero layer third) &&
    (done.zone (.player opponent .hand)).isEmpty &&
    (done.zone (.player third .hand)).length == (if targetLeaves then 0 else 1)

#guard peak false == some true
#guard peak true == some true

private def giftedToken (card : CardDef) (slot : ZoneKind) (token : CardDef) (choice : Nat) : Option Bool := do
  let (choosing, trigger) ← prepare card slot [token]
  let (stacked, events) ← (step 64 choosing ⟨.player opponent, .pickTrigger trigger.id⟩).toOption
  let resolving ← runActions stacked passes
  let pick (p : PlayerId) : Action := ⟨.player p, .pickMode choice⟩
  let done ← runActions resolving [pick opponent]
  let recipient := if choice == 0 then third else payer
  return !(events.any fun event => match event with
    | .targetedHero .. => true
    | _ => false) &&
    !(legalActions resolving).contains (pick payer) &&
    seats.all fun player =>
      controlledPermanentCount done player token.id == (if player == recipient then 1 else 0)

#guard [(TCC_031, ZoneKind.chest, TCC_107), (TCC_032, .arms, TCC_105),
    (TCC_033, .legs, FabCards.WTR.WTR_225)].all fun (card, slot, token) =>
  [0, 1].all fun choice => giftedToken card slot token choice == some true

end FabTest.TccCivicEquipmentSimulations
