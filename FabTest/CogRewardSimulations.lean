module

import FabCards.SEA
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.CogRewardSimulations

open Fab FabTest.CruSimulationFixtures

private def cog := FabCards.SEA.SEA_042
private def gold := FabCards.DYN.DYN_243
private def attack := FabCards.WTR.WTR_203_R

private def ids (s : GameState) (card : CardDef) : List ObjId :=
  (s.zone (.player opponent .permanent)).filter fun id =>
    (s.cardDefOf? id).any (·.id == card.id)

private def chooseItem (s : GameState) (item : ObjId) : Option GameState := do
  let .chooseModal chooser _ _ _ choices _ :: _ := s.pending | none
  let index ← choices.findIdx? fun
    | .prim (.finishGalvanize _ candidate) => candidate == item
    | _ => false
  runActions s [⟨.player chooser, .pickMode index⟩]

private def protect (card : CardDef) (repeatOnCog useGold : Bool) : Option Bool := do
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, cog, gold, attack]⟩, turn := 4, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let s := createTokens (createTokens s opponent cog.id 2) opponent gold.id 1
  let [cog1, cog2] ← some (ids s cog) | none
  let [gold1] ← some (ids s gold) | none
  let (s, attacker) ← placeInHand s payer attack
  let (s, blocker) ← placeInHand s opponent card
  let s ← runActions s (⟨.player payer, .playCard attacker⟩ :: (passBoth ++ passBoth))
  let queued ← runActions s [⟨.player opponent, .defendCard blocker⟩, ⟨.player opponent, .defendDone⟩]
  let [trigger] ← some queued.pendingTriggers | none
  let choices ← runActions queued ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player opponent, .pickTrigger trigger.id⟩] ++ passBoth)
  let first ← chooseItem choices (if useGold then gold1 else cog1)
  let firstDone := match first.pending.head? with | some (.chooseModal ..) => false | _ => true
  let done ← if useGold || !repeatOnCog then
    if firstDone then some first else none
  else do
    let second ← chooseItem first cog2
    runActions second [⟨.player opponent, .pickMode 0⟩]
  let link ← done.combat.bind CombatChain.activeLink?
  let [source] ← some link.defending | none
  let destroyed := if useGold then 0 else if repeatOnCog then 2 else 1
  return (ids done cog).length == 2 - destroyed &&
    (ids done gold).length == (if useGold then 0 else 1 + destroyed) &&
    objEffectiveDefense done source == card.front.defense.map
      (· + if repeatOnCog && !useGold then 2 else 1)

#guard protect FabCards.SEA.SEA_004_Y true false == some true
#guard protect FabCards.SEA.SEA_004_Y true true == some true
#guard protect FabCards.PEN.PEN_165_Y false false == some true

end FabTest.CogRewardSimulations
