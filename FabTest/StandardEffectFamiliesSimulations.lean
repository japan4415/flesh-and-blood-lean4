module

import FabCards.EVR
import FabCards.OMN
import FabCards.PEN
import FabCards.SEA
import FabCards.SUP
import FabCards.TCC
import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.OMN
meta import FabCards.PEN
meta import FabCards.SEA
meta import FabCards.SUP
meta import FabCards.TCC
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.StandardEffectFamiliesSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def attacker (label : String) (profession : ClassType) : CardDef :=
  { id := ⟨label⟩
    front := {
      name := label, types := [.action], subtypes := [.attack],
      supertypes := [.class_ profession], power := some 4, defense := some 2, pitch := some 3,
      cost := some { resources := 2, actionPoints := 1 } } }

private def guardian := attacker "Guardian fixture" .guardian
private def mechanic := attacker "Mechanologist fixture" .mechanologist

private def board (cards : List CardDef) : GameState :=
  let start : GameState := {
    config := .ccDuel, cards := ⟨guardian :: mechanic :: cards⟩,
    turn := 5, active := some payer, turnOrder := [payer, opponent], phase := .actionPhase,
    pending := [.priority payer 0] }
  (((start.setLife payer 26).setLife opponent 26).setPool payer { resources := 12, actionPoints := 3 })
    |>.setPool opponent { resources := 3 }

private def defenseOffer (card : CardDef) (zone : ZoneKind) (choose : List Action) :
    Option (GameState × ChainLink) := do
  let (s, attack) ← placeInHand (board [card, WTR.WTR_075, SUP.SUP_241, OMN.OMN_203]) payer guardian
  let (s, blocker) ← placeCard s opponent zone card
  let defending ← runActions s ([⟨.player payer, .playCard attack⟩] ++ passBoth ++ passBoth)
  let next ← if card.front.hasType .defenseReaction then do
    let played ← runActions defending ([⟨.player opponent, .defendDone⟩] ++ passBoth ++
      [⟨.player payer, .pass⟩, ⟨.player opponent, .playCard blocker⟩])
    runActions played passBoth.reverse
  else runActions defending [⟨.player opponent, .defendCard blocker⟩, ⟨.player opponent, .defendDone⟩]
  let [trig] := next.pendingTriggers | none
  let paid ← runActions next ([⟨.player payer, .pickTriggerStart opponent⟩,
    ⟨.player opponent, .pickTrigger trig.id⟩] ++ passBoth ++ choose)
  let link ← paid.combat.bind CombatChain.activeLink?
  return (paid, link)

private def paidDefense (card : CardDef) (zone : ZoneKind) (bonus : Nat) (pay : Bool) : Option Bool := do
  let (s, link) ← defenseOffer card zone [⟨.player opponent, .pickMay pay⟩]
  return linkTotalDefense s link == clampNonNeg (card.front.defense.getD 0) + (if pay then bonus else 0) &&
    (s.poolOf opponent).resources == (if pay then 2 else 3)

#guard [UPR.UPR_203_R, UPR.UPR_204_Y, UPR.UPR_205_B].all fun card =>
  paidDefense card .hand 2 true == some true && paidDefense card .hand 2 false == some true
#guard paidDefense SUP.SUP_214 .head 2 true == some true

private def tobyOnlyBuffsItself : Option Bool := do
  let equipment := SUP.SUP_214
  let (s, attack) ← placeInHand (board [equipment]) payer guardian
  let (s, helm) ← placeCard s opponent .head equipment
  let (s, other) ← placeInHand s opponent mechanic
  let blocking ← runActions s ([⟨.player payer, .playCard attack⟩] ++ passBoth ++ passBoth)
  let waiting ← runActions blocking [⟨.player opponent, .defendCard helm⟩,
    ⟨.player opponent, .defendCard other⟩, ⟨.player opponent, .defendDone⟩]
  let [trig] := waiting.pendingTriggers | none
  let resolved ← runActions waiting ([⟨.player payer, .pickTriggerStart opponent⟩,
    ⟨.player opponent, .pickTrigger trig.id⟩] ++ passBoth ++ [⟨.player opponent, .pickMay true⟩])
  let link ← resolved.combat.bind CombatChain.activeLink?
  return linkTotalDefense resolved link ==
    clampNonNeg (equipment.front.defense.getD 0) + clampNonNeg (mechanic.front.defense.getD 0) + 2

#guard tobyOnlyBuffsItself == some true

private def paidTokens (card token : CardDef) (zone : ZoneKind) (count : Nat) (multiple : Bool) : Option Bool := do
  let answer := if multiple then [Action.mk (.player opponent) (.pickMode count)] else []
  let spend := if count > 0 then [Action.mk (.player opponent) (.pickMay true)] else []
  let (s, _) ← defenseOffer card zone (answer ++ spend)
  return controlledPermanentCount s opponent token.id == count && (s.poolOf opponent).resources == 3 - count

#guard [0, 1, 2, 3].all fun count =>
  paidTokens SUP.SUP_275 SUP.SUP_241 .legs count true == some true &&
  paidTokens PEN.PEN_022_Y WTR.WTR_075 .hand count true == some true
#guard paidTokens OMN.OMN_147_Y OMN.OMN_203 .hand 1 false == some true

private def startEffect (card : CardDef) (tokens : List CardDef := []) : Option (GameState × ObjId) := do
  let (s, source) ← placeCard (board (card :: tokens)) payer .permanent card
  let start := { s with
    phase := .startPhase, pending := [.startPhaseWork payer, .actionPhaseStart payer] }
  let (waiting, _) ← (advance 64 start []).toOption
  let [trig] := waiting.pendingTriggers | none
  let resolved ← runActions waiting [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trig.id⟩]
  return (resolved, source)

private def nextGuardian (card : CardDef) (bonus discount : Nat) : Option Bool := do
  let (s, source) ← startEffect card
  let s := s.setPool payer { resources := 5, actionPoints := 3 }
  let (s, attack) ← placeInHand s payer guardian
  let otherCost := (modifiedCardPlayCost s payer mechanic).resources
  let paid ← runActions s [⟨.player payer, .playCard attack⟩]
  let opened ← runActions paid passBoth
  let link ← opened.combat.bind CombatChain.activeLink?
  return (opened.locate source).isNone && otherCost == 2 &&
    (paid.poolOf payer).resources == 5 - (2 - discount) &&
    linkAttackPower opened link == 4 + bonus

#guard [(TCC.TCC_037_R, 6, 0), (TCC.TCC_042_Y, 5, 0), (TCC.TCC_038_R, 5, 1), (TCC.TCC_043_Y, 4, 1)].all
  fun (card, bonus, reduction) => nextGuardian card bonus reduction == some true

private def twoSteps : Option Bool := do
  let (after, source) ← startEffect SUP.SUP_075_B [SUP.SUP_239, TCC.TCC_105]
  return (after.locate source).isNone && controlledPermanentCount after payer SUP.SUP_239.id == 1 &&
    controlledPermanentCount after payer TCC.TCC_105.id == 3

#guard twoSteps == some true

private def rotary (card : CardDef) (bonus : Nat) (boosted : Bool) : Option Bool := do
  let initial := board [card]
  let (s, source) ← placeInHand { initial with boostsThisTurn := if boosted then [payer] else [] } payer card
  let (s, next) ← placeInHand s payer mechanic
  let resolved ← runActions s (⟨.player payer, .playCard source⟩ :: passBoth)
  let played ← runActions resolved (⟨.player payer, .playCard next⟩ :: passBoth)
  let link ← played.combat.bind CombatChain.activeLink?
  let zone := if boosted then ZoneKind.deck else .graveyard
  let found := (resolved.zone (.player payer zone)).any fun id => (resolved.obj? id).any (·.kind.cardId? == some card.id)
  return found && linkAttackPower played link == 4 + bonus

#guard [(EVR.EVR_082_R, 1), (EVR.EVR_083_Y, 2), (EVR.EVR_084_B, 3)].all fun (card, bonus) =>
  rotary card bonus true == some true && rotary card bonus false == some true

private def rabble : Option Bool := do
  let card := SEA.SEA_137_B
  let (s, top) ← placeCard (board [card]) payer .deck guardian
  let (s, attack) ← placeInHand s payer card
  let opened ← runActions s (⟨.player payer, .playCard attack⟩ :: passBoth)
  let [trig] := opened.pendingTriggers | none
  let settled ← runActions opened ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trig.id⟩] ++ passBoth)
  let link ← settled.combat.bind CombatChain.activeLink?
  return linkAttackPower settled link == clampNonNeg (card.front.power.getD 0) + 3 &&
    (settled.zone (.player payer .deck)).head? == some top

#guard rabble == some true

private def vipox : Option Bool := do
  let card := UPR.UPR_188_R
  let (s, attack) ← placeInHand (board [card]) payer card
  let (s, _) ← placeInHand s opponent guardian
  let (s, _) ← placeInHand s opponent mechanic
  let opened ← runActions s (⟨.player payer, .playCard attack⟩ :: (passBoth ++ passBoth))
  let hit ← runActions opened (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let [trig] := hit.pendingTriggers | none
  let settled ← runActions hit ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trig.id⟩] ++ passBoth)
  return settled.lifeOf opponent == 26 - card.front.power.getD 0 - 2 &&
    (settled.zone (.player opponent .hand)).length == 2

#guard vipox == some true

end FabTest.StandardEffectFamiliesSimulations
