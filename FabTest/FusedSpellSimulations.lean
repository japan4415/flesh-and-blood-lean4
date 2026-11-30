module

import FabCards.ELE
import FabTest.CruSimulationFixtures
meta import FabCards.ELE
meta import FabTest.CruSimulationFixtures

namespace FabTest.FusedSpellSimulations

open Fab FabTest.CruSimulationFixtures

private def ordinary := FabCards.WTR.WTR_203_R
private def frostbite := FabCards.ELE.ELE_111

private def material (talent : Talent) : CardDef :=
  { id := ⟨"fused-spell-fixture-talent"⟩, front :=
    { name := "Synthetic reveal card", supertypes := [.talent talent], types := [.action] } }

private def nonAttack : CardDef :=
  { id := ⟨"fused-spell-fixture-play-as-instant"⟩, front :=
    { name := "Synthetic action", types := [.action], cost := some { actionPoints := 1 },
      playEffect := some { body := .prim (.gainLife .controller (.const 2)) } } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[ordinary, frostbite, nonAttack] ++ cards⟩, active := some payer,
      turn := 4, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let ready := ((s.setLife payer 22).setLife opponent 22).setPool payer { actionPoints := 1, resources := 8 }
  ready.setPool opponent { resources := 8 }

private def play (p : PlayerId) (id : ObjId) : Action := ⟨.player p, .playCard id⟩
private def offer (p : PlayerId) (pay : Bool) : Action := ⟨.player p, .pickMay pay⟩
private def reveal (p : PlayerId) (id : ObjId) : Action := ⟨.player p, .pickHandCostCard id⟩

private def payFusion (s : GameState) (p : PlayerId) (id : ObjId) (pay : Bool) : Option GameState :=
  runActions s (offer p pay :: if pay then [reveal p id] else [])

private def castAttack (s : GameState) (card : CardDef) (talent : Talent)
    (pay : Bool) : Option GameState := do
  let (s, f) ← placeInHand s payer (material talent)
  let (s, id) ← placeInHand s payer card
  let offered ← runActions s [play payer id]
  let paid ← payFusion offered payer f pay
  runActions paid passBoth

private def resolveTrigger (s : GameState) (target : Option PlayerId := none) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart trigger.controller⟩,
    ⟨.player trigger.controller, .pickTrigger trigger.id target⟩] ++ passBoth)

private def snow (card : CardDef) (pay : Bool) : Option Bool := do
  let started ← castAttack (board [card, material .ice]) card .ice pay
  let defending ← runActions started passBoth
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let finished ← if pay then resolveTrigger hit else some hit
  return controlledPermanentCount finished opponent frostbite.id == (if pay then 1 else 0) &&
    controlledPermanentCount finished payer frostbite.id == 0 && finished.pendingTriggers.isEmpty

#guard [FabCards.ELE.ELE_022_R, FabCards.ELE.ELE_023_Y, FabCards.ELE.ELE_024_B].all fun card =>
  snow card true == some true && snow card false == some true

private def shock (card : CardDef) (goAgain pay : Bool) : Option Bool := do
  let started ← castAttack (board [card, material .lightning]) card .lightning pay
  let finished ← if pay then resolveTrigger started (some opponent) else some started
  let link ← finished.combat.bind CombatChain.activeLink?
  return finished.lifeOf opponent == (if pay then 21 else 22) && finished.lifeOf payer == 22 &&
    linkHasKeyword finished link .goAgain == (pay && goAgain) && finished.pendingTriggers.isEmpty

#guard [FabCards.ELE.ELE_070_R, FabCards.ELE.ELE_071_Y, FabCards.ELE.ELE_072_B].all fun card =>
  shock card true true == some true && shock card true false == some true
#guard [FabCards.ELE.ELE_073_R, FabCards.ELE.ELE_074_Y, FabCards.ELE.ELE_075_B].all fun card =>
  shock card false true == some true && shock card false false == some true

private def instantAfterFusion (card : CardDef) (pay : Bool) : Option Bool := do
  let (s, held) ← placeInHand (board [card, material .lightning]) payer nonAttack
  let attacking ← castAttack s card .lightning pay
  let asInstant : Action := ⟨.player payer, .playCard held true⟩
  let available := (legalActions attacking).contains asInstant
  if pay then
    let resolved ← runActions attacking (asInstant :: passBoth)
    return available && resolved.lifeOf payer == 24 && (resolved.poolOf payer).actionPoints == 0
  else
    return !available && !(step 64 attacking asInstant).isOk

#guard [FabCards.ELE.ELE_076_R, FabCards.ELE.ELE_077_Y, FabCards.ELE.ELE_078_B].all fun card =>
  instantAfterFusion card true == some true && instantAfterFusion card false == some true

private def wildwood (card : CardDef) (damaged pay : Bool) : Option Bool := do
  let s := board [card, material .earth]
  let s := { s with arcaneDamageThisTurn := if damaged then
    [{ controller := payer, source := ⟨0⟩, target := opponent, amount := 1 }] else [] }
  let attacking ← castAttack s card .earth pay
  let link ← attacking.combat.bind CombatChain.activeLink?
  let printed := (card.front.power.getD 0).toNat
  return linkAttackPower attacking link == printed + (if damaged then 2 else 0) + (if pay then 2 else 0)

#guard [FabCards.ELE.ELE_082_R, FabCards.ELE.ELE_083_Y, FabCards.ELE.ELE_084_B].all fun card =>
  [false, true].all fun damaged => [false, true].all fun pay => wildwood card damaged pay == some true

private def inspire (card : CardDef) (damage : Int) (pay : Bool) : Option Bool := do
  let (s, f) ← placeInHand (board [card, material .lightning]) payer (material .lightning)
  let (s, id) ← placeInHand s payer card
  let declared ← runActions s [play payer id, ⟨.player payer, .pickHeroTarget opponent⟩]
  let paid ← payFusion declared payer f pay
  let finished ← runActions paid passBoth
  return finished.lifeOf opponent == 22 - (if pay then damage else 0) && finished.lifeOf payer == 22

#guard [(FabCards.ELE.ELE_088_R, 3), (FabCards.ELE.ELE_089_Y, 2), (FabCards.ELE.ELE_090_B, 1)].all
  fun (card, damage) => inspire card damage true == some true && inspire card damage false == some true

private def gale (card : CardDef) (payFusionCost payResources : Bool) : Option Bool := do
  let s := board [card, material .ice]
  let (s, attackId) ← placeInHand s payer ordinary
  let (s, held) ← placeInHand s payer ordinary
  let (s, f) ← placeInHand s opponent (material .ice)
  let (s, react) ← placeInHand s opponent card
  let defending ← runActions s (play payer attackId :: (passBoth ++ passBoth))
  let window ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++
    [⟨.player payer, .pass⟩, play opponent react]))
  let paid ← payFusion window opponent f payFusionCost
  let resolving ← runActions paid passBoth.reverse
  let finished ← if !payFusionCost then some resolving else
    runActions resolving [offer payer payResources]
  return (finished.poolOf payer).resources == (if payFusionCost && payResources then 6 else 8) &&
    (finished.zone (.player payer .hand)).contains held == (!payFusionCost || payResources)

#guard [FabCards.ELE.ELE_007_R, FabCards.ELE.ELE_008_Y, FabCards.ELE.ELE_009_B].all fun card =>
  gale card false false == some true && gale card true true == some true && gale card true false == some true

end FabTest.FusedSpellSimulations
