module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.ChainsOfMephetis

open Fab FabCards FabTest.CruSimulationFixtures

private def chains := DTD.DTD_170_B
private def doom := CounterKind.named "Doom"

private def draw : CardDef := {
  id := ⟨"Chains fixture draw spell"⟩
  front := {
    name := "Fixture Draw", types := [.instant], cost := some {}
    playEffect := some { body := .prim (.draw .controller (.const 2)) } } }

private def extra : CardDef := {
  id := ⟨"Chains fixture top card"⟩
  front := { name := "Fixture Top Card", types := [.instant], cost := some {} } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[chains, draw, extra]⟩, active := some payer,
    turn := 3, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def install (fromBanished : Bool) : Option (GameState × ObjId) := do
  let (s, held) ← placeCard board payer (if fromBanished then .banished else .hand) chains
  let installed ← runActions s (act (.playCard held) :: passBoth)
  let [aura] := installed.zone (.player payer .permanent) | none
  return (installed, aura)

private def upkeep (fromBanished keep : Bool) : Option Bool := do
  let (installed, aura) ← install fromBanished
  let (queued, _) ← (advance 64 { installed with
    turn := 5, phase := .startPhase, pending := [.startPhaseWork payer, .actionPhaseStart payer] } []).toOption
  let [trigger] := queued.pendingTriggers | none
  let choices := if fromBanished then [act (.pickMode (if keep then 0 else 1))] else []
  let resolved ← runActions queued ([act (.pickTriggerStart payer), act (.pickTrigger trigger.id)] ++ choices)
  return chains.wfBool && (installed.obj? aura).any (fun obj => obj.counterCount doom == (if fromBanished then 1 else 0)) &&
    (resolved.locate aura == some (.player payer .permanent)) == (fromBanished && keep) &&
    (!fromBanished || !keep || (resolved.obj? aura).any (fun obj => obj.counterCount doom == 0))

private def drawing (player : PlayerId) (actionPhase : Bool) : Option Bool := do
  let (installed, _) ← install true
  let (s, _) ← placeCard installed player .deck extra
  let (s, _) ← placeCard s player .deck extra
  let (s, spell) ← placeInHand s player draw
  let s := { s with phase := (if actionPhase then .actionPhase else .endPhase), pending := [.priority player 0] }
  let other := if player == payer then opponent else payer
  let waiting ← runActions s [⟨.player player, .playCard spell⟩, ⟨.player player, .pass⟩]
  let (result, events) ← (step 64 waiting ⟨.player other, .pass⟩).toOption
  let banished := result.zone (.player player .banished)
  let hand := result.zone (.player player .hand)
  return (events.countP fun | .drawn _ _ => true | _ => false) == (if actionPhase then 0 else 2) &&
    (events.countP fun | .banished owner _ false _ => owner == player | _ => false) == (if actionPhase then 2 else 0) &&
    (result.zone (.player player .deck)).isEmpty &&
    banished.length == (if actionPhase then 2 else 0) && hand.length == (if actionPhase then 0 else 2) &&
    banished.all (hasBanishedPlayPermission result player) &&
    banished.all (!hasBanishedPlayPermission result.finishTurnEffects player ·)

#guard upkeep false false == some true
#guard upkeep true false == some true
#guard upkeep true true == some true
#guard [payer, opponent].all fun player => drawing player true == some true && drawing player false == some true

end FabTest.ChainsOfMephetis
