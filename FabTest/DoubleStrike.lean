module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.DoubleStrike

open Fab FabCards FabTest.CruSimulationFixtures

private def card := UPR.UPR_160_R

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }

private def resolveAttack (s : GameState) (id : ObjId) : Option GameState := do
  let play : Action := ⟨.player payer, .playCard id⟩
  let attacking ← runActions s (play :: passBoth ++ passBoth)
  runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth ++ passBoth)

private def replay : Option Bool := do
  let banished := Zone.player payer .banished
  let (s, oldCopy) ← placeCard board payer .banished card
  let (s, original) ← placeInHand s payer card
  let resolved ← resolveAttack s original
  let banishedState ← resolveSingleTrigger resolved
  let [again] := (banishedState.zone banished).filter (· != oldCopy) | none
  let closed := (closeCombatChainStep banishedState).1
  let replayed ← resolveAttack banishedState again
  let chain ← replayed.combat
  let [later, first] := chain.links | none
  return card.wfBool && first.goAgainGranted && later.goAgainGranted &&
    first.damageDealt == 1 && later.damageDealt == 1 &&
    (first.attack.any (fun id => !(replayed.zone .combatChain).contains id)) &&
    (later.attack.any (replayed.zone .combatChain).contains) &&
    hasBanishedPlayPermission banishedState payer again && !(hasBanishedPlayPermission banishedState payer oldCopy) &&
    !(hasBanishedPlayPermission closed payer again) && replayed.zone banished == [oldCopy] &&
    replayed.pendingTriggers.isEmpty && (replayed.poolOf payer).actionPoints == 1

private def externalPermission : Option Bool := do
  let (s, held) ← placeCard board payer .banished card
  let permission : ContinuousEffect := {
    id := 40, source := ⟨41⟩, controller := payer, target := .obj held,
    op := .allowBanishedPlay none, duration := .thisTurn, timestamp := ⟨40⟩ }
  let resolved ← resolveAttack { s with activeEffects := [permission] } held
  let [trigger] := resolved.pendingTriggers | none
  let link ← resolved.combat.bind CombatChain.activeLink?
  return link.playedFromBanished && link.attack == some trigger.source

#guard replay == some true
#guard externalPermission == some true

end FabTest.DoubleStrike
