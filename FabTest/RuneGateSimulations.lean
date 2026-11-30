module

import FabCards.DTD
import FabCards.ARC
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.ARC
meta import FabTest.CruSimulationFixtures

namespace FabTest.RuneGateSimulations

open Fab FabTest.CruSimulationFixtures

private def rune := FabCards.ARC.runechantToken

private def board (cards : List CardDef) (resources : Nat := 0) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨rune :: cards⟩, active := some payer, turn := 4
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources, actionPoints := 1 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def gateCard (card : CardDef) : Option Bool := do
  let base ← card.front.cost.map (·.resources)
  let (initial, banished) ← placeCard (board [card]) payer .banished card
  let (initial, hand) ← placeInHand initial payer card
  let rivalRunes := createTokens initial opponent rune.id base
  let short := createTokens rivalRunes payer rune.id (base - 1)
  let funded := createTokens rivalRunes payer rune.id base
  let hidden := updateSingleObject funded banished (fun obj => { obj with faceDown := true })
  let paid ← runActions funded [play banished]
  let layer ← (paid.zone .stack).head?
  let ordinary ← runActions funded [play hand]
  let ignored ← runActions hidden [play banished] <|> some hidden
  return (base == 0 || !(legalActions short).contains (play banished)) &&
    !(legalActions hidden).contains (play banished) &&
    (legalActions funded).contains (play banished) &&
    (paid.layerMeta.get? layer.n).any (·.runeGated) &&
    (paid.poolOf payer).actionPoints == 0 && (paid.poolOf payer).resources == 0 &&
    (ordinary.locate hand == some (.player payer .hand)) && ignored.zone .stack == [] &&
    paid.pendingTriggers.length == base && controlledPermanentCount paid payer rune.id == base

#guard [FabCards.DTD.DTD_152_R, FabCards.DTD.DTD_153_Y, FabCards.DTD.DTD_154_B,
  FabCards.DTD.DTD_155_R, FabCards.DTD.DTD_156_Y, FabCards.DTD.DTD_157_B,
  FabCards.DTD.DTD_158_R, FabCards.DTD.DTD_159_Y, FabCards.DTD.DTD_160_B].all fun card =>
  gateCard card == some true

private def alternatePermission (useGate : Bool) : Option Bool := do
  let card := FabCards.DTD.DTD_158_R
  let cost ← card.front.cost.map (·.resources)
  let state := createTokens (board [card] cost) payer rune.id cost
  let (s, source) ← placeCard state payer .banished card
  let permission : ContinuousEffect :=
    { id := s.nextTimestamp, source, controller := payer, target := .obj source
      op := .allowBanishedPlay none, timestamp := ⟨s.nextTimestamp⟩ }
  let ready := { s with activeEffects := [permission], nextTimestamp := s.nextTimestamp + 1 }
  let choosing ← runActions ready [play source]
  let cancelled ← runActions choosing [⟨.player payer, .cancelPlay⟩]
  let paid ← runActions choosing [⟨.player payer, .pickMay useGate⟩]
  let layer ← (paid.zone .stack).head?
  return cancelled.locate source == some (.player payer .banished) && cancelled.poolOf payer == ready.poolOf payer &&
    (paid.layerMeta.get? layer.n).any (·.runeGated == useGate) &&
    (paid.poolOf payer).resources == (if useGate then cost else 0)

#guard alternatePermission true == some true
#guard alternatePermission false == some true

private def taxAndChain : Option Bool := do
  let card := FabCards.DTD.DTD_155_R
  let cost ← card.front.cost.map (·.resources)
  let state := createTokens (board [card] 1) payer rune.id cost
  let (s, source) ← placeCard state payer .banished card
  let tax : ContinuousEffect :=
    { id := s.nextTimestamp, source, controller := payer, target := .player payer
      op := .addCostRes 1, timestamp := ⟨s.nextTimestamp⟩ }
  let ready := { s with activeEffects := [tax], nextTimestamp := s.nextTimestamp + 1 }
  let paid ← runActions ready [play source]
  let (stacked, _) ← (step 64 paid ⟨.player payer, .pickTriggerStart payer⟩).toOption
  let ordered ← runActions stacked (paid.pendingTriggers.map fun trigger =>
    ⟨.player payer, .pickTrigger trigger.id (some opponent)⟩)
  let pulses := (List.replicate paid.pendingTriggers.length passBoth).flatten
  let defending ← runActions ordered (pulses ++ passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let attack ← link.attack
  return (paid.poolOf payer).resources == 0 && link.runeGated &&
    evalCondition defending payer attack false .runeGated && bloodDebtCount defending payer == 0

#guard taxAndChain == some true

end FabTest.RuneGateSimulations
