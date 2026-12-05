module

import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.MaulingQiDamageBatch

open Fab FabTest.CruSimulationFixtures
open FabCards.TCC

private def third : PlayerId := ⟨2⟩
private def fourth : PlayerId := ⟨3⟩
private def seats := [payer, opponent, third, fourth]
private def card := TCC_088_R

private def board : GameState :=
  let s : GameState := {
    config := { format := .upf, mode := .upf 4 }
    cards := ⟨[card]⟩, active := some payer, turn := 4, turnOrder := seats
    phase := .actionPhase, pending := [.priority payer 0] }
  seats.foldl (fun state player => state.setLife player 20) s

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def trigger (previous : String) (hit : Bool) : Option (List PendingTrigger) := do
  let (s, source) ← addObject board .combatChain {
    kind := .card ⟨0⟩ card.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let attackLki := captureLki s source payer
  let link : ChainLink := {
    linkId := ⟨2⟩, attacker := payer, defender := opponent
    attack := some source, attackLki, hit }
  let before := { link with
    linkId := ⟨1⟩, attack := none
    attackLki := { attackLki with name := previous, names := [previous] }, hit := false }
  let live := { s with combat := some { step := .damage, links := [link, before] } }
  return attackDamageTriggers live link

#guard card.wfBool &&
  (trigger "Crouching Tiger" true).map (List.map (·.effect)) == some [.damageOpposingHeroes .generic 1] &&
  trigger "Other Ninja attack" true == some [] && trigger "Crouching Tiger" false == some []

private def run (s : GameState) (effect : Effect) : Option (GameState × List Event) :=
  (advance 64 { s with pending := [.run payer ⟨100⟩ false [] [effect]] } []).toOption

private def shield (player : PlayerId) : ReplacementEffect :=
  { id := 1000 + player.n, source := ⟨0⟩, controller := player
    stage := .prevention, action := .shieldPrevent 1 }

private def multiplayer (first : PlayerId) : Option Bool := do
  let s := { board with activeReplacements := [shield opponent, shield third] }
  let withAmp := (execPrim s payer ⟨0⟩ [] (.amp .controller 2)).1
  let (choosing, before) ← run withAmp (.damageOpposingHeroes .generic 1)
  let .chooseDamageOrder chooser _ _ recipients .generic :: _ := choosing.pending | none
  let (done, events) ← (step 64 choosing (act (.pickHeroTarget first))).toOption
  return chooser == payer && recipients == [(opponent, 1), (third, 1), (fourth, 1)] &&
    before.isEmpty && seats.all (fun player => choosing.lifeOf player == 20) &&
    events == [.damageDealt fourth .generic 1] && done.lifeOf fourth == 19 &&
    done.lifeOf payer == 20 && done.lifeOf opponent == 20 && done.lifeOf third == 20 &&
    done.arcaneDamageThisTurn.isEmpty && done.nonArcaneDamageThisTurn == [(payer, 1)] &&
    (ampReplacements done payer).length == 1

#guard [opponent, third, fourth].all fun first => multiplayer first == some true

private def simultaneousDefeat : Option Bool := do
  let s := ((board.setLife opponent 1).setLife third 1).setLife fourth 0
  let (done, events) ← run s (.damageOpposingHeroes .generic 1)
  return events == [
    .damageDealt opponent .generic 1, .heroDealtLethalDamage payer opponent,
    .damageDealt third .generic 1, .heroDealtLethalDamage payer third] &&
    done.lifeOf opponent == 0 && done.lifeOf third == 0 && done.result == some (.won [payer])

#guard simultaneousDefeat == some true

end FabTest.MaulingQiDamageBatch
