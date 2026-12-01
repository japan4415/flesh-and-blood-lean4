module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.SourceBanishRewardSimulations

open Fab FabTest.CruSimulationFixtures

private def ordinary := FabCards.WTR.WTR_203_R

private def payload (types : List CardType) (subtypes : List Subtype) (color : ColorStrip) : CardDef :=
  { id := ⟨"source-banish-fixture-payload"⟩, front :=
    { name := "Fixture banished card", types, subtypes, color := some color } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, active := some payer, turn := 4, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0], cards := ⟨ordinary :: cards⟩ }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 2, resources := 8 }

private def trigger (s : GameState) : Option GameState := do
  let [active] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger active.id⟩] ++ passBoth)

private def attack (s : GameState) (card : CardDef) : Option GameState := do
  let (s, source) ← placeInHand s payer card
  runActions s (⟨.player payer, .playCard source⟩ :: (passBoth ++ passBoth))

private def reward (card top : CardDef) (expected wantsDraw : Bool) : Option Bool := do
  let (s, _) ← placeCard (board [card, top]) payer .deck ordinary
  let (s, topId) ← placeCard s opponent .deck top
  let defending ← attack s card
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let banished ← trigger hit
  let resolved ← if expected then trigger banished else some banished
  return resolved.lifeOf payer == (if expected then 21 else 20) &&
    (resolved.zone (.player payer .hand)).length == (if expected && wantsDraw then 1 else 0) &&
    (resolved.zone (.player opponent .banished)).length == 1 &&
    (resolved.locate topId).isNone && banished.pendingTriggers.length == (if expected then 1 else 0)

#guard [(FabCards.MST.MST_106_R, .red), (FabCards.MST.MST_107_Y, .yellow),
        (FabCards.MST.MST_108_B, .blue)].all fun (card, matching) =>
  let mismatch := if matching == .red then .blue else .red
  reward card (payload [.instant] [] matching) true true == some true &&
  reward card (payload [.instant] [] mismatch) false true == some true

#guard [FabCards.MST.MST_118_R, FabCards.MST.MST_119_Y, FabCards.MST.MST_120_B].all fun card =>
  reward card (payload [.action] [.attack] .red) true false == some true &&
  reward card (payload [.action] [.aura] .red) false false == some true

#guard [FabCards.MST.MST_121_R, FabCards.MST.MST_122_Y, FabCards.MST.MST_123_B].all fun card =>
  [.attackReaction, .defenseReaction, .instant].all (fun type =>
    reward card (payload [type] [] .red) true false == some true) &&
  reward card (payload [.action] [.attack] .red) false false == some true

#guard [FabCards.MST.MST_124_R, FabCards.MST.MST_125_Y, FabCards.MST.MST_126_B].all fun card =>
  reward card (payload [.action] [.aura] .red) true false == some true &&
  reward card (payload [.action] [.attack] .red) false false == some true

private def unassociatedBanish : Option Bool := do
  let card := FabCards.MST.MST_106_R
  let top := payload [.action] [.attack] .red
  let other : CardDef :=
    { id := ⟨"source-banish-fixture-other-origin"⟩, front :=
      { name := "Fixture independent banish", types := [.instant], cost := some {},
        playEffect := some { body := .prim (.banishTopDeck (.seated opponent) 1 false) } } }
  let (s, _) ← placeCard (board [card, top, other]) opponent .deck top
  let (s, source) ← placeInHand s payer other
  let attacking ← attack s card
  let ready ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth)
  let banished ← runActions ready (⟨.player payer, .playCard source⟩ :: passBoth)
  return banished.pendingTriggers.isEmpty && banished.lifeOf payer == 20 &&
    (banished.zone (.player opponent .banished)).length == 1

#guard unassociatedBanish == some true

end FabTest.SourceBanishRewardSimulations
