module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrArcaneRewardSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVR

private def board (cards : List CardDef) (active : PlayerId := payer) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 4, active := some active,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { resources := 8, actionPoints := 3 }

private def hero : CardDef :=
  { id := ⟨"Test hero for arcane rewards"⟩, front := { name := "Test hero for arcane rewards", types := [.hero] } }

private def source (name : String) (kind : CardType) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [kind] } }

private def shield (s : GameState) (prevent : Nat) : GameState :=
  if prevent == 0 then s else { s with activeReplacements := [
    { id := 0, source := ⟨999⟩, controller := opponent, stage := .prevention,
      action := .shieldPrevent prevent (some .arcane), optional := false }] }

private def aethervein (prevent : Nat) (amp : Bool) : Option Bool := do
  let fodder := source "Test card drawn by Aethervein" .action
  let (heroes, target) ← placeCard (board [EVR_121, hero, fodder]) opponent .hero hero
  let (equipped, staff) ← placeCard heroes payer .weapon EVR_121
  let deck ← (List.range 3).foldlM (fun s _ => (placeCard s payer .deck fodder).map Prod.fst) equipped
  let shielded := shield deck prevent
  let amplification : ReplacementEffect :=
    { id := 1, source := ⟨998⟩, controller := payer, stage := .standard,
      action := .ampDamage 2, optional := false }
  let ready := if amp then { shielded with activeReplacements := amplification :: shielded.activeReplacements }
    else shielded
  let use : Action := ⟨.player payer, .activateAbility staff 0 (some target)⟩
  let resolved ← runActions ready (use :: passBoth)
  let dealt := (if amp then 3 else 1) - prevent
  return (resolved.zone (.player payer .hand)).length == dealt &&
    resolved.lifeOf opponent == 40 - Int.ofNat dealt && (resolved.poolOf payer).resources == 5 &&
    !(legalActions resolved).contains use

#guard [0, 1, 2].all fun prevent => [false, true].all fun amp => aethervein prevent amp == some true

private def wildfire (offTurn : Bool) (prevent : Nat) : Option Bool := do
  let spell := if offTurn then { EVR_123_R with front := { EVR_123_R.front with instantTiming := some .offTurn } }
    else EVR_123_R
  let action := source "Test action affected by Wildfire" .action
  let instant := source "Test instant outside Wildfire filter" .instant
  let (withAction, first) ← placeInHand (board [spell, action, instant] (if offTurn then opponent else payer)) payer action
  let (withOpponent, second) ← placeInHand withAction opponent action
  let (withInstant, third) ← placeInHand withOpponent payer instant
  let (hand, card) ← placeInHand withInstant payer spell
  let ready := shield hand prevent
  let committed ← runActions ready ([⟨.player payer, .playCard card offTurn⟩,
    ⟨.player payer, .pickHeroTarget opponent⟩] ++ passBoth)
  let deal (controller recipient : PlayerId) (origin : ObjId) (kind : DamageKind) (amount : Nat) :=
    applyDamageWithPrevention committed recipient kind amount (some (controller, origin))
  let firstAction := deal payer opponent first .arcane 1
  let otherAction := deal opponent payer second .arcane 1
  let instantOutcome := deal payer opponent third .arcane 1
  let physical := deal payer opponent first .physical 1
  let initial := 4 - prevent
  let more := if offTurn then Int.ofNat initial else 0
  return committed.lifeOf opponent == 40 - Int.ofNat initial &&
    firstAction.1.lifeOf opponent == committed.lifeOf opponent - 1 - more &&
    otherAction.1.lifeOf payer == 39 - more &&
    instantOutcome.1.lifeOf opponent == committed.lifeOf opponent - 1 &&
    physical.1.lifeOf opponent == committed.lifeOf opponent - 1

#guard [false, true].all fun offTurn => [0, 2, 4].all fun prevent =>
  wildfire offTurn prevent == some true

end FabTest.EvrArcaneRewardSimulations
