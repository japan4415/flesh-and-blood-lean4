module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.ChainReaction

open Fab FabCards FabTest.CruSimulationFixtures

private def trap := HNT.HNT_253_Y

private def attack (goAgain : Bool) : CardDef := {
  id := ⟨if goAgain then "Chain Reaction fixture Go Again attack" else "Chain Reaction fixture attack"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 4,
    keywords := if goAgain then [.goAgain] else [], cost := some { actionPoints := 1 } } }

private def action : CardDef := {
  id := ⟨"Chain Reaction fixture action"⟩
  front := {
    name := "Fixture Action", types := [.action], cost := some { actionPoints := 1 },
    playEffect := some { body := .prim (.gainLife .controller (.const 1)) } } }

private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def scenario (goAgain eligible accept : Bool) : Option Bool := do
  let incoming := attack goAgain
  let held := if eligible then action else incoming
  let base : GameState := {
    config := .ccDuel, cards := ⟨[trap, incoming, action]⟩, active := some payer, turn := 3,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((base.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }
  let (s, swing) ← placeInHand s payer incoming
  let (s, response) ← placeInHand s opponent trap
  let (s, decoy) ← placeInHand s opponent action
  let (s, hidden) ← placeCard s opponent .arsenal held
  let s := updateSingleObject s hidden (fun card => { card with faceDown := true })
  let blocking ← runActions s (⟨.player payer, .playCard swing⟩ :: passBoth ++ passBoth)
  let reaction ← runActions blocking (defend .defendDone :: passBoth)
  let queued ← runActions reaction
    ([⟨.player payer, .pass⟩, defend (.playCard response)] ++ passBoth.reverse)
  if !goAgain then
    return queued.pendingTriggers.isEmpty && (queued.obj? hidden).any (·.faceDown) &&
      !canPlayCard queued opponent hidden true
  let selecting ← resolveSingleTrigger queued
  if !eligible then
    return (selecting.obj? hidden).any (·.faceDown) && !canPlayCard selecting opponent hidden true
  let chosen ← runActions selecting [defend (.pickMode (if accept then 1 else 0))]
  let allowed := canPlayCard chosen opponent hidden true
  let exactPermission := !canPlayCard chosen opponent decoy true
  if !accept then return !allowed && exactPermission && (chosen.obj? hidden).any (·.faceDown)
  let priority ← match chosen.pending with
    | .priority hero _ :: _ => if hero == payer then runActions chosen [⟨.player payer, .pass⟩] else some chosen
    | _ => none
  let resolved ← runActions priority (defend (.playCard hidden true) :: passBoth.reverse)
  return trap.wfBool && allowed && exactPermission && (chosen.obj? hidden).any (!·.faceDown) &&
    !canPlayCard chosen opponent hidden && resolved.lifeOf opponent == 21 &&
    (resolved.poolOf opponent).actionPoints == 0 && (resolved.zone (.player opponent .arsenal)).isEmpty

#guard scenario true true true == some true
#guard scenario true true false == some true
#guard scenario true false true == some true
#guard scenario false true true == some true

end FabTest.ChainReaction
