module

import FabCards.EVO
import FabCards.EVR
import FabCards.HNT
import FabCards.MPG
import FabCards.OUT
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabCards.EVR
meta import FabCards.HNT
meta import FabCards.MPG
meta import FabCards.OUT
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.PrintedActivationTriggerSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def combatCard (kind : String) (keywords : List KeywordInst := []) : CardDef :=
  { id := ⟨kind⟩
    front := {
      name := kind, types := [.action], subtypes := [.attack], keywords,
      cost := some { actionPoints := 1 }, power := some 5, defense := some 2 } }

private def plain := combatCard "Printed fixture attack"
private def stealth := combatCard "Printed fixture Stealth" [.stealth]
private def overpower := combatCard "Printed fixture Overpower" [.overpower]

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[plain, stealth, overpower, TCC.TCC_105, TCC.TCC_107,
      WTR.WTR_075, ARC.ARC_112, HNT.HNT_167, SUP.SUP_241] ++ cards⟩,
    turn := 6, active := some payer, turnOrder := [payer, opponent], phase := .actionPhase,
    pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { resources := 10, actionPoints := 3 }

private def performActivation (card : CardDef) (zone : ZoneKind) (cost ap : Nat) (life : Int)
    (token : Option (CardId × Nat)) : Option Bool := do
  let (s, id) ← placeCard (board [card]) payer zone card
  let paid ← runActions s [⟨.player payer, .activateAbility id 0⟩]
  let resolved ← runActions paid passBoth
  return (paid.locate id).isNone && (resolved.poolOf payer).actionPoints == ap &&
    (resolved.poolOf payer).resources == 10 - cost && resolved.lifeOf payer == life &&
    token.all (fun (reward, count) => controlledPermanentCount resolved payer reward == count)

#guard performActivation MON.MON_240 .legs 3 4 24 none == some true
#guard performActivation EVR.EVR_103 .arms 0 3 24 (some (ARC.ARC_112.id, 2)) == some true
#guard performActivation EVR.EVR_183_B .permanent 0 3 26 none == some true
#guard performActivation MPG.MPG_006 .head 0 2 24 (some (WTR.WTR_075.id, 2)) == some true
#guard performActivation PEN.PEN_092 .weapon 1 3 24 (some (ARC.ARC_112.id, 1)) == some true

private def resolveSingle (s : GameState) (controller : PlayerId) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart controller⟩,
    ⟨.player controller, .pickTrigger trigger.id⟩] ++ passBoth)

private def afterAttack (state : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand state payer card
  runActions s (⟨.player payer, .playCard id⟩ :: passBoth)

private def nextStealth (card : CardDef) (qualifies : Bool) : Option Bool := do
  let follow := if qualifies then stealth else plain
  let (s, next) ← placeInHand (board [card]) payer follow
  let entered ← afterAttack s card
  let prepared ← resolveSingle entered payer
  let defending ← runActions prepared passBoth
  let openChain ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))
  let following ← runActions openChain (⟨.player payer, .playCard next⟩ :: passBoth)
  let link ← following.combat.bind CombatChain.activeLink?
  return link.linkId.n == 2 && linkAttackPower following link == (if qualifies then 6 else 5)

#guard [OUT.OUT_033_R, OUT.OUT_034_Y, OUT.OUT_035_B].all fun card =>
  nextStealth card true == some true && nextStealth card false == some true

private def block (state : GameState) (card attacking : CardDef) : Option GameState := do
  let (s, defender) ← placeInHand state opponent card
  let attack ← afterAttack s attacking
  let defended ← runActions attack passBoth
  runActions defended [⟨.player opponent, .defendCard defender⟩, ⟨.player opponent, .defendDone⟩]

private def field (card : CardDef) (powers : Bool) : Option Bool := do
  let guarded ← block (board [card]) card (if powers then overpower else plain)
  let adjusted ← if powers then resolveSingle guarded opponent else some guarded
  let link ← adjusted.combat.bind CombatChain.activeLink?
  return linkTotalDefense adjusted link ==
    clampNonNeg (card.front.defense.getD 0) + (if powers then 2 else 0)

#guard [EVO.EVO_231_R, EVO.EVO_232_Y, EVO.EVO_233_B].all fun card =>
  field card true == some true && field card false == some true

private def markedAttack (card : CardDef) (marked : Bool) : Option Bool := do
  let s := board [card]
  let entered ← afterAttack (if marked then markPlayer s opponent else s) card
  let resolved ← if marked then resolveSingle entered payer else some entered
  return controlledPermanentCount resolved payer HNT.HNT_167.id == (if marked then 1 else 0)

#guard [HNT.HNT_158_R, HNT.HNT_159_R, HNT.HNT_160_R].all fun card =>
  markedAttack card true == some true && markedAttack card false == some true

private def vigor (existing : Bool) : Option Bool := do
  let card := HVY.HVY_181_R
  let s := board [card]
  let defended ← block (if existing then createTokens s opponent TCC.TCC_107.id 1 else s) card plain
  let resolved ← resolveSingle defended opponent
  return resolved.lifeOf opponent == (if existing then 25 else 24)

#guard vigor true == some true
#guard vigor false == some true

private def escalate (card token : CardDef) (existing : Bool) : Option Bool := do
  let s := board [card]
  let entered ← afterAttack (if existing then createTokens s payer token.id 1 else s) card
  let after ← resolveSingle entered payer
  return controlledPermanentCount after payer token.id == (if existing then 4 else 0)

#guard [false, true].all fun existing =>
  escalate SUP.SUP_022_R SUP.SUP_241 existing == some true &&
  escalate SUP.SUP_084_B TCC.TCC_105 existing == some true

private def emptyHand (empty : Bool) : Option Bool := do
  let card := SUP.SUP_004_Y
  let s := board [card]
  let (s, _) ← if empty then some (s, ⟨0⟩) else placeInHand s opponent stealth
  let defended ← block s card plain
  let after ← resolveSingle defended opponent
  let link ← after.combat.bind CombatChain.activeLink?
  return after.crowdResponsesThisTurn.contains (opponent, .cheer) == empty &&
    linkTotalDefense after link == clampNonNeg (card.front.defense.getD 0) + (if empty then 6 else 0)

#guard emptyHand true == some true
#guard emptyHand false == some true

private def hunter (attacking : Bool) : Option Bool := do
  let card := HNT.HNT_246_Y
  let owner := if attacking then payer else opponent
  let (s, discarded) ← placeInHand (board [card]) owner stealth
  let chosen ← if attacking then afterAttack s card else block s card plain
  let after ← resolveSingle chosen owner
  return (after.locate discarded).isNone && (after.zone (.player owner .graveyard)).length == 1

#guard hunter true == some true
#guard hunter false == some true

end FabTest.PrintedActivationTriggerSimulations
