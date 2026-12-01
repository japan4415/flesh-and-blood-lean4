module

import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.AttackRecipientHistorySimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def strike : CardDef :=
  { id := ⟨"received-history-attack"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack]
      cost := some { actionPoints := 1 }, power := some 2 } }

private def creature : CardDef :=
  { id := ⟨"received-history-ally"⟩
    front := { name := "Fixture ally", types := [.action], subtypes := [.ally], life := some 10 } }

private def board (equipment : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[equipment, strike, creature]⟩
    active := some opponent, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority opponent 0] }
  ((s.setLife payer 35).setLife opponent 35).setPool opponent { actionPoints := 4 }

private def enter (s : GameState) (id : ObjId) (target : ActionKind) : Option GameState :=
  runActions s [⟨.player opponent, .playCard id⟩, ⟨.player opponent, target⟩,
    ⟨.player opponent, .pass⟩, ⟨.player payer, .pass⟩]

private def continueChain : Nat → GameState → Option GameState
  | 0, _ => none
  | fuel + 1, s => do
    if s.combat.any (·.step == .resolution) then some s else
    let action ← (legalFrameActions s).find? (fun action =>
      action.kind == .pass || action.kind == .defendDone)
    continueChain fuel (← runActions s [action])

private def armor (card : CardDef) (slot : ZoneKind) : Option Bool := do
  let (s, source) ← placeCard (board card) payer slot card
  let (s, ally) ← placeCard s payer .permanent creature
  let (s, first) ← placeInHand s opponent strike
  let (s, second) ← placeInHand s opponent strike
  let (s, third) ← placeInHand s opponent strike
  let aimedAtAlly ← enter s first (.pickObjectTarget ally)
  let firstFinished ← continueChain 12 aimedAtAlly
  let oneAttack ← enter firstFinished second (.pickHeroTarget payer)
  let secondFinished ← continueChain 12 oneAttack
  let twoAttacks ← enter secondFinished third (.pickHeroTarget payer)
  let (cleaned, _) ← (advance 64 { twoAttacks with pending := [.endTurnCleanup opponent] } []).toOption
  let printed := card.front.defense.getD 0
  return aimedAtAlly.attackRecipientsThisTurn.isEmpty && oneAttack.attackRecipientsThisTurn == [payer] &&
    twoAttacks.attackRecipientsThisTurn == [payer, payer] && cleaned.attackRecipientsThisTurn.isEmpty &&
    objEffectiveDefense oneAttack source == some printed &&
    objEffectiveDefense twoAttacks source == some (printed + 2) &&
    objEffectiveDefense cleaned source == some printed

#guard armor MPW.MPW_140 .head == some true
#guard armor MPW.MPW_141 .chest == some true
#guard armor MPW.MPW_142 .arms == some true
#guard armor MPW.MPW_143 .legs == some true

end FabTest.AttackRecipientHistorySimulations
