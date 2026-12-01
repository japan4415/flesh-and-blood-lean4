module

import FabCards.IAR
import FabCards.OMN
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabCards.OMN
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.TriggeredLivingTargetSimulations

open Fab FabTest.CruSimulationFixtures

private def ally : CardDef :=
  { id := ⟨"arcane-target-fixture-ally"⟩
    front := { name := "Living target", types := [.action], subtypes := [.ally], life := some 7 } }

private def hero : CardDef :=
  { id := ⟨"arcane-target-fixture-hero"⟩
    front := { name := "Live hero", types := [.hero], life := some 24, intellect := some 4 } }

private def shield := FabCards.MON.MON_104
private def fate := FabCards.PEN.PEN_120

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨ally :: hero :: shield :: fate :: cards⟩,
      turn := 5, phase := .actionPhase, active := some payer, turnOrder := [payer, opponent],
      pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { actionPoints := 1, resources := 8 }

private def declare (waiting : GameState) (target : ObjId) : Option GameState := do
  let [trigger] := waiting.pendingTriggers | none
  runActions waiting [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id none (some target)⟩]

private def coreReaction (card : CardDef) (amount : Nat) (targetsHero : Bool) :
    Option Bool := do
  let (s, source) ← placeCard (board [card]) payer .permanent card
  let (s, heroId) ← placeCard s payer .hero hero
  let (s, allyId) ← placeCard s opponent .permanent ally
  let (waiting, _) ← (advance 64 { s with pending := [.actionPhaseStart payer] } []).toOption
  let stacked ← declare waiting (if targetsHero then heroId else allyId)
  let resolved ← runActions stacked passBoth
  let exhausted := (resolved.locate source).isNone
  return exhausted && resolved.lifeOf opponent == 24 &&
    (if targetsHero then resolved.lifeOf payer == 24 - Int.ofNat amount
      else resolved.lifeOf payer == 24 &&
        (livingPermanent? resolved allyId).any (fun (_, life) => life == 7 - Int.ofNat amount))

#guard [(FabCards.OMN.OMN_103_R, 4), (FabCards.OMN.OMN_104_Y, 3), (FabCards.OMN.OMN_105_B, 2)].all
  fun (card, amount) => coreReaction card amount true == some true && coreReaction card amount false == some true

private def targetLeaves : Option Bool := do
  let card := FabCards.OMN.OMN_103_R
  let (s, source) ← placeCard (board [card]) payer .permanent card
  let (s, target) ← placeCard s opponent .permanent ally
  let (waiting, _) ← (advance 64 { s with pending := [.actionPhaseStart payer] } []).toOption
  let stacked ← declare waiting target
  let removed := (destroyObject stacked target).1
  let resolved ← runActions removed passBoth
  return resolved.locate source == some (.player payer .permanent) && resolved.lifeOf opponent == 24

#guard targetLeaves == some true

private def gloomblade (card : CardDef) : Option Bool := do
  let (s, target) ← placeCard (board [card]) opponent .permanent ally
  let (s, source) ← placeCard s payer .banished card
  let defending ← runActions s ([⟨.player payer, .playCard source⟩,
    ⟨.player payer, .pickHeroTarget opponent⟩] ++ passBoth ++ passBoth)
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let stacked ← declare hit target
  let settled ← runActions stacked passBoth
  return hit.lifeOf opponent < 24 && settled.lifeOf opponent == hit.lifeOf opponent &&
    (livingPermanent? settled target).any (fun (_, life) => life == 5)

#guard [FabCards.IAR.IAR_117_R, FabCards.IAR.IAR_118_Y, FabCards.IAR.IAR_119_B].all
  fun card => gloomblade card == some true

private def premonition (card : CardDef) (amount : Nat) (warded : Bool) : Option Bool := do
  let (s, heroId) ← placeCard (board [card]) opponent .hero hero
  let (s, allyId) ← placeCard s opponent .permanent ally
  let (s, spell) ← placeInHand s payer card
  let ready := if warded then createTokens s opponent shield.id 1 else s
  let result ← runActions ready ([⟨.player payer, .playCard spell⟩,
    ⟨.player payer, .pickObjectTarget (if warded then heroId else allyId)⟩] ++ passBoth)
  return result.lifeOf opponent == 24 && controlledPermanentCount result payer fate.id == (if warded then 0 else 1) &&
    (livingPermanent? result allyId).any (fun (_, life) => life == 7 - Int.ofNat (if warded then 0 else amount))

#guard [(FabCards.PEN.PEN_114_R, 3), (FabCards.PEN.PEN_115_Y, 2), (FabCards.PEN.PEN_116_B, 1)].all
  fun (card, amount) => premonition card amount false == some true
#guard premonition FabCards.PEN.PEN_116_B 1 true == some true

end FabTest.TriggeredLivingTargetSimulations
