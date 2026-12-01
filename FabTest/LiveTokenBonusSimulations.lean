module

import FabCards.HVY
import FabCards.PEN
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.PEN
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.LiveTokenBonusSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    cards := ⟨[HVY.HVY_240, WTR.WTR_075, TCC.TCC_105, TCC.TCC_107, SUP.SUP_239, SUP.SUP_241] ++ cards⟩,
    config := GameConfig.ccDuel, active := some payer, turnOrder := [payer, opponent],
    phase := .actionPhase, pending := [.priority payer 0] }
  (((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 10 })

private def armor (card : CardDef) (zone : ZoneKind) (first second : CardId)
    (firstBonus bothBonus : Int) : Option Bool := do
  let (s, id) ← placeCard (board [card]) payer zone card
  let base := objEffectiveDefense s id
  let other := createTokens s opponent first 1
  let duplicate := createTokens other payer first 2
  let both := createTokens duplicate payer second 1
  return objEffectiveDefense other id == base &&
    objEffectiveDefense duplicate id == base.map (· + firstBonus) &&
    objEffectiveDefense both id == base.map (· + bothBonus)

#guard armor HVY.HVY_011 .head HVY.HVY_240.id TCC.TCC_105.id 1 2 == some true
#guard armor SUP.SUP_011 .chest SUP.SUP_239.id SUP.SUP_241.id 0 2 == some true

private def basalt : Option Bool := do
  let card := PEN.PEN_019
  let (s, id) ← placeCard (board [card]) payer .legs card
  let token := createTokens s payer WTR.WTR_075.id 1
  return objEffectiveDefense token id == (objEffectiveDefense s id).map (· + 1)

#guard basalt == some true

private def powerAndReward : Option Bool := do
  let card := SUP.SUP_070_B
  let (s, id) ← placeInHand (board [card]) payer card
  let fortified := createTokens s payer TCC.TCC_105.id 2
  let attacking ← runActions fortified (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))
  let link ← attacking.combat.bind CombatChain.activeLink?
  let removed := (attacking.zone (.player payer .permanent)).foldl
    (fun board token => (destroyObject board token).1) attacking
  let queued ← runActions removed (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let [ability] := queued.pendingTriggers | none
  let rewarded ← runActions queued ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger ability.id⟩] ++ passBoth)
  let power := (card.front.power.getD 0).toNat
  return linkAttackPower attacking link == power + 1 && linkAttackPower removed link == power &&
    controlledPermanentCount rewarded payer TCC.TCC_105.id == 1 &&
    controlledPermanentCount rewarded payer TCC.TCC_107.id == 1

#guard powerAndReward == some true

end FabTest.LiveTokenBonusSimulations
