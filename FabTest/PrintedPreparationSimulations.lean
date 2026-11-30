module

import FabCards.EVR
import FabCards.HVY
import FabCards.IAR
import FabCards.MON
import FabCards.OMN
import FabCards.PEN
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.HVY
meta import FabCards.IAR
meta import FabCards.MON
meta import FabCards.OMN
meta import FabCards.PEN
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.PrintedPreparationSimulations

open Fab FabTest.CruSimulationFixtures

private def attack (traits : List Supertype := []) (arrow : Bool := false) : CardDef :=
  { id := ⟨"prepared-attack"⟩
    front :=
      { name := "Prepared attack"
        types := [.action]
        supertypes := traits
        subtypes := if arrow then [.attack, .arrow] else [.attack]
        power := some 4
        cost := some { actionPoints := 1 } } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4,
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 10, actionPoints := 1 }

private def stackTrigger (s : GameState) (target : Option PlayerId := none) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player trigger.controller, .pickTrigger trigger.id target⟩]

private def prepareAttack (buff : CardDef) (token : Option CardDef) (traits : List Supertype)
    (bonus : Nat) (arrow : Bool := false) : Option Bool := do
  let fighter := attack traits arrow
  let top := FabCards.WTR.WTR_205_B
  let bow := FabCards.ARC.ARC_040
  let state := board ([buff, fighter, top, bow] ++ token.toList)
  let state ← if arrow then (placeCard state payer .weapon bow).map Prod.fst else some state
  let (s, id) ← placeInHand state payer buff
  let (s, deckCard) ← placeCard s payer .deck top
  let prepared ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let ready ← if arrow then runActions prepared [⟨.player payer, .optPick true⟩] else some prepared
  let (ready, attacker) ← placeCard ready payer (if arrow then .arsenal else .hand) fighter
  let announced ← runActions ready [⟨.player payer, .playCard attacker⟩]
  let announced ← if announced.pendingTriggers.isEmpty then some announced
    else do
      let trigger ← stackTrigger announced (some opponent)
      runActions trigger passBoth
  let attacking ← runActions announced passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  let waiting := attacking.activeEffects.countP fun effect =>
    match effect.target with | .nextAttack _ => true | _ => false
  return token.all (fun aura => controlledPermanentCount prepared payer aura.id == 1) &&
    ready.zone (.player payer .deck) == [deckCard] &&
    linkAttackPower attacking link == 4 + bonus && waiting == (if bonus == 0 then 1 else 0)

private def leadWithPower := [FabCards.HVY.HVY_152_R, FabCards.HVY.HVY_153_Y, FabCards.HVY.HVY_154_B]
private def leadWithSpeed := [FabCards.HVY.HVY_172_R, FabCards.HVY.HVY_173_Y, FabCards.HVY.HVY_174_B]
private def leadWithHeart := [FabCards.HVY.HVY_192_R, FabCards.HVY.HVY_193_Y, FabCards.HVY.HVY_194_B]
private def joltstep := [FabCards.OMN.OMN_080_R, FabCards.OMN.OMN_081_Y, FabCards.OMN.OMN_082_B]
private def sins := [FabCards.IAR.IAR_141_R, FabCards.IAR.IAR_142_Y, FabCards.IAR.IAR_143_B]
private def glide := [FabCards.EVR.EVR_100_R, FabCards.EVR.EVR_101_Y, FabCards.EVR.EVR_102_B]

#guard (leadWithPower.zip [3,2,1]).all fun (card, n) =>
  prepareAttack card (some FabCards.TCC.TCC_105) [.class_ .brute] n == some true &&
  prepareAttack card (some FabCards.TCC.TCC_105) [.class_ .guardian] n == some true &&
  prepareAttack card (some FabCards.TCC.TCC_105) [.class_ .warrior] 0 == some true
#guard (leadWithSpeed.zip [3,2,1]).all fun (card, n) =>
  prepareAttack card (some FabCards.HVY.HVY_240) [.class_ .warrior] n == some true
#guard (leadWithHeart.zip [3,2,1]).all fun (card, n) =>
  prepareAttack card (some FabCards.TCC.TCC_107) [.class_ .guardian] n == some true
#guard (joltstep.zip [3,2,1]).all fun (card, n) =>
  prepareAttack card (some FabCards.OMN.OMN_203) [.talent .lightning] n == some true
#guard (sins.zip [3,2,1]).all fun (card, n) =>
  prepareAttack card (some FabCards.ARC.runechantToken) [.talent .shadow] n == some true
#guard (glide.zip [3,2,1]).all fun (card, n) =>
  prepareAttack card none [.class_ .ranger] n true == some true

private def arcane (card : CardDef) (target : PlayerId) (damage : Nat) : Option Bool := do
  let (s, id) ← placeInHand (board [card]) payer card
  let waiting ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let stacked ← stackTrigger waiting (some target)
  let resolved ← runActions stacked passBoth
  return resolved.lifeOf target == 20 - Int.ofNat damage &&
    resolved.arcaneDamageDealtTo payer target == damage && resolved.combat.isSome

#guard [FabCards.MON.MON_232_R, FabCards.MON.MON_233_Y, FabCards.MON.MON_234_B].all
  fun card => arcane card opponent 2 == some true && arcane card payer 2 == some true
#guard [FabCards.MON.MON_235_R, FabCards.MON.MON_236_Y, FabCards.MON.MON_237_B].all
  fun card => arcane card opponent 1 == some true

private def defend (card : CardDef) (amount : Nat) : Option Bool := do
  let (s, id) ← placeInHand (board [card, attack []]) payer (attack [])
  let (s, held) ← placeInHand s opponent card
  let attacking ← runActions s (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))
  let window ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ [⟨.player payer, .pass⟩])
  let defended ← runActions window (⟨.player opponent, .playCard held⟩ :: passBoth.reverse)
  let stacked ← stackTrigger defended
  let resolved ← runActions stacked passBoth
  let link ← resolved.combat.bind CombatChain.activeLink?
  return linkAttackPower resolved link == 4 - amount

#guard [(FabCards.PEN.PEN_331_R, 3), (FabCards.PEN.PEN_332_Y, 2), (FabCards.PEN.PEN_333_B, 1)].all
  fun (card, amount) => defend card amount == some true

private def intimidate (card : CardDef) : Option Bool := do
  let held := FabCards.WTR.WTR_205_B
  let (s, id) ← placeInHand (board [card, held]) payer card
  let (s, _) ← placeInHand s opponent held
  let waiting ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let stacked ← stackTrigger waiting
  let resolved ← runActions stacked passBoth
  let [banished] ← some (resolved.zone (.player opponent .banished)) | none
  return (resolved.obj? banished).any (·.faceDown) &&
    (resolved.zone (.player opponent .hand)).isEmpty && resolved.delayedTriggers.any (·.source == banished)

#guard [FabCards.SUP.SUP_107_R, FabCards.SUP.SUP_108_Y, FabCards.SUP.SUP_109_B].all
  fun card => intimidate card == some true

end FabTest.PrintedPreparationSimulations
