module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.LifeLossOnCloseSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def marker : CardDef :=
  { id := ⟨"Life loss fixture marker"⟩
    front := { name := "Life loss fixture marker", types := [.action], cost := some {}, defense := some 10 } }

private def runechant := ARC.ARC_112

private def board (cards : List CardDef) : GameState :=
  let start : GameState := {
    config := .ccDuel, cards := ⟨marker :: runechant :: cards⟩,
    turn := 5, active := some payer, turnOrder := [payer, opponent], phase := .actionPhase,
    pending := [.priority payer 0] }
  (start.setLife payer 24).setLife opponent 24

private def strike (s : GameState) (player : PlayerId) : GameState :=
  (applyDamageWithPrevention s player .arcane 1).1

private def lifeHistory : Option Bool := do
  let s := board []
  let shield : ReplacementEffect := {
    id := 0, source := ⟨0⟩, controller := payer, stage := .prevention,
    action := .shieldPrevent 3 (some .arcane) }
  let prevented := strike { s with activeReplacements := [shield] } payer
  let injured := strike (strike s opponent) opponent
  let dealt := injured.loseLife payer 2
  let snapshot := injured.snapshot
  let back := dealt.restore snapshot
  let (ending, _) ← microStep { dealt with pending := [.endTurnCleanup payer] }
  return prevented.heroesWithLifeLossThisTurn.isEmpty &&
    injured.heroesWithLifeLossThisTurn == [opponent] &&
    dealt.heroesWithLifeLossThisTurn == [payer, opponent] &&
    back.heroesWithLifeLossThisTurn == [opponent] &&
    ending.heroesWithLifeLossThisTurn.isEmpty

#guard lifeHistory == some true

private def closeWith (s : GameState) (card : CardDef) : Option GameState := do
  let (s, source) ← addObject s .combatChain {
    kind := .card ⟨s.nextId⟩ card.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let link : ChainLink := {
    linkId := ⟨1⟩, attack := some source, attacker := payer, defender := opponent,
    attackLki := captureLki s source payer }
  let start := { s with
    combat := some { step := .resolution, links := [link] }, pending := [.combatStep .close source] }
  let (waiting, _) ← (advance 64 start []).toOption
  let [trig] := waiting.pendingTriggers | none
  runActions waiting [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trig.id⟩]

private def rewards (card : CardDef) (life : Bool) (amount : Nat) : Option Bool := do
  let s := board [card]
  let s := if amount ≥ 1 then (strike s opponent) else s
  let s := if amount ≥ 2 then s.loseLife payer 2 else s
  let resolved ← closeWith s card
  return resolved.lifeOf payer == s.lifeOf payer + (if life then Int.ofNat amount else 0) &&
    controlledPermanentCount resolved payer runechant.id == (if life then 0 else amount) &&
    resolved.combat.isNone

#guard [(DTD.DTD_143_R, true), (DTD.DTD_144_Y, true), (DTD.DTD_145_B, true),
    (DTD.DTD_146_R, false), (DTD.DTD_147_Y, false), (DTD.DTD_148_B, false)].all fun (card, life) =>
  [0, 1, 2].all fun damaged => rewards card life damaged == some true

private def spreads (card : CardDef) (zone : ZoneKind) : Option Bool := do
  let (s, spared) ← placeCard (board [card]) payer zone marker
  let (s, banished) ← placeCard s opponent zone marker
  let resolved ← closeWith (strike s opponent) card
  let after ← if zone == .deck then some resolved else do
    let (selected, _) ← (step 64 resolved ⟨.player opponent, .pickShuffleCard (some banished)⟩).toOption
    if (legalActions selected).contains ⟨.player opponent, .pickShuffleCard none⟩ then
      runActions selected [⟨.player opponent, .pickShuffleCard none⟩]
    else some selected
  return after.locate spared == some (.player payer zone) &&
    (after.zone (.player opponent zone)).isEmpty &&
    (after.zone (.player opponent .banished)).length == 1 && after.combat.isNone

#guard spreads DTD.DTD_137_B .hand == some true
#guard spreads DTD.DTD_138_Y .arsenal == some true
#guard spreads DTD.DTD_139_R .deck == some true

end FabTest.LifeLossOnCloseSimulations
