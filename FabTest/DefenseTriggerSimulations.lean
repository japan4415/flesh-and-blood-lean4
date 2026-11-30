module

import FabCards.FST
import FabCards.HNT
import FabCards.IAR
import FabCards.MPA
import FabTest.CruSimulationFixtures
meta import FabCards.FST
meta import FabCards.HNT
meta import FabCards.IAR
meta import FabCards.MPA
meta import FabTest.CruSimulationFixtures

namespace FabTest.DefenseTriggerSimulations

open Fab FabTest.CruSimulationFixtures

private def testAttack : CardDef := FabCards.WTR.WTR_203_R

private def board (others : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨testAttack :: others⟩, active := some payer, turn := 3
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let funded := start.setPool payer { resources := 6, actionPoints := 1 }
  ((funded.setLife payer 20).setLife opponent 20).setPool opponent { resources := 6 }

private def announceAttack (start : GameState) : Option GameState := do
  let (inHand, id) ← placeInHand start payer testAttack
  runActions inHand (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))

private def choosePendingTrigger (queued : GameState) : Option GameState := do
  let start ← runActions queued [⟨.player payer, .pickTriggerStart payer⟩]
  let choice ← (legalFrameActions start).find? fun action =>
    match action.kind with
    | .pickTrigger .. => true
    | _ => false
  runActions start [choice]

private def declaredBlock (card : CardDef) (others : List CardDef := []) : Option GameState := do
  let ready ← announceAttack (board (card :: others))
  let (withTop, _) ← placeCard ready opponent .deck testAttack
  let (withDefender, id) ← placeInHand withTop opponent card
  runActions withDefender [⟨.player opponent, .defendCard id⟩, ⟨.player opponent, .defendDone⟩]

private def optOnBlock (card : CardDef) : Option Bool := do
  let queued ← declaredBlock card
  let [trigger] ← some queued.pendingTriggers | none
  let stacked ← choosePendingTrigger queued
  let choosing ← runActions stacked passBoth
  let .chooseOpt defending cardId _ _ _ :: _ := choosing.pending | none
  return trigger.controller == opponent && defending == opponent &&
    (choosing.cardDefOf? cardId).any (·.id == testAttack.id)

#guard optOnBlock FabCards.IAR.IAR_239_R == some true
#guard optOnBlock FabCards.IAR.IAR_240_Y == some true
#guard optOnBlock FabCards.IAR.IAR_241_B == some true

private def canopy : Option Bool := do
  let might := FabCards.TCC.TCC_105
  let queued ← declaredBlock FabCards.FST.TER_027_B [might]
  let stacked ← choosePendingTrigger queued
  let complete ← runActions stacked passBoth
  let [token] ← some (complete.zone (.player opponent .permanent)) | none
  return (complete.cardDefOf? token).any (·.id == might.id) &&
    (complete.zone (.player payer .permanent)).isEmpty

#guard canopy == some true

private def viral : Option Bool := do
  let viralDiffusion := FabCards.MPA.AMO_019_R
  let diseases := [FabCards.OUT.Meta.OUT_234_meta, FabCards.OUT.Meta.OUT_235_meta,
    FabCards.OUT.Meta.OUT_236_meta]
  let ready ← announceAttack (board (viralDiffusion :: diseases))
  let (withTrap, id) ← placeInHand ready opponent viralDiffusion
  let reactions ← runActions withTrap
    (⟨.player opponent, .defendDone⟩ :: (passBoth ++ [⟨.player payer, .pass⟩]))
  let paid ← runActions reactions [⟨.player opponent, .playCard id⟩]
  let queued ← runActions paid [⟨.player opponent, .pass⟩, ⟨.player payer, .pass⟩]
  let stacked ← choosePendingTrigger queued
  let complete ← runActions stacked passBoth
  let tokens := (complete.zone (.player payer .permanent)).filterMap complete.cardDefOf?
  return tokens.length == 3 &&
    diseases.all (fun disease => tokens.any (·.id == disease.id)) &&
    (complete.zone (.player opponent .permanent)).isEmpty

#guard viral == some true

private def armorBonus (weapon : CardDef) (isDagger : Bool) : Option Bool := do
  let cowl := FabCards.MPA.MPA_137
  let (armed, source) ← placeCard (board [weapon, cowl]) payer .weapon weapon
  let (equipped, armor) ← placeCard armed opponent .head cowl
  let ready ← runActions equipped (⟨.player payer, .attackWeapon source⟩ :: (passBoth ++ passBoth))
  let declared ← runActions ready [⟨.player opponent, .defendCard armor⟩, ⟨.player opponent, .defendDone⟩]
  if isDagger then
    let stacked ← choosePendingTrigger declared
    let resolved ← runActions stacked passBoth
    let link ← resolved.combat.bind CombatChain.activeLink?
    return linkTotalDefense resolved link == 2
  else
    let link ← declared.combat.bind CombatChain.activeLink?
    return declared.pendingTriggers.isEmpty && linkTotalDefense declared link == 1

#guard armorBonus FabCards.HNT.HNT_009 true == some true
#guard armorBonus FabCards.WTR.WTR_115 false == some true

private def spawnAgainst (hero : CardDef) (isAssassin : Bool) : Option Bool := do
  let spawn := FabCards.MPA.MPA_100_R
  let pox := FabCards.OUT.Meta.OUT_234_meta
  let (configured, _) ← placeCard (board [spawn, hero, pox]) opponent .hero hero
  let (ready, id) ← placeInHand configured payer spawn
  let attacked ← runActions ready (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))
  let hit ← runActions attacked (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  if isAssassin then
    let stacked ← choosePendingTrigger hit
    let resolved ← runActions stacked passBoth
    let [token] ← some (resolved.zone (.player opponent .permanent)) | none
    return (resolved.cardDefOf? token).any (·.id == pox.id)
  else
    return hit.pendingTriggers.isEmpty && (hit.zone (.player opponent .permanent)).isEmpty

#guard spawnAgainst FabCards.MPA.Meta.MPA_003_meta true == some true
#guard spawnAgainst FabCards.WTR.WTR_114 false == some true

end FabTest.DefenseTriggerSimulations
