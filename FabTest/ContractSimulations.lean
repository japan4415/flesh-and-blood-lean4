module

import FabCards.DYN
import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.ContractSimulations

open Fab FabTest.CruSimulationFixtures

private def silver := FabCards.EVR.EVR_195

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨silver :: cards⟩
      turn := 3, phase := .actionPhase, active := some payer, turnOrder := [payer, opponent]
      pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 8, actionPoints := 2 }

private def victim (typ : CardType) (attack : Bool) (cost : Option Nat) (defense : Option Int)
    (goAgain := false) : CardDef :=
  { id := ⟨"contract-victim"⟩
    front := {
      name := "Banish fixture"
      types := [typ]
      subtypes := if attack then [.attack] else []
      cost := cost.map (fun resources => { resources })
      power := if attack then some 1 else none
      defense
      keywords := if goAgain then [.goAgain] else []
    } }

private def readyToHit (s : GameState) (attack : CardDef) : Option GameState := do
  let (ready, id) ← placeInHand s payer attack
  let defending ← runActions ready (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))
  runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def chooseTriggers (s : GameState) : Option GameState :=
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩] ++
    s.pendingTriggers.map (fun trigger => ⟨.player payer, .pickTrigger trigger.id⟩))

private def contractReward (attack target : CardDef) (fulfills : Bool) : Option Bool := do
  let (ready, _) ← placeCard (board [attack, target]) opponent .deck target
  let hit ← readyToHit ready attack
  let hitStacked ← chooseTriggers hit
  let beforeBanish ← runActions hitStacked [⟨.player payer, .pass⟩]
  let (banished, events) ← (step 64 beforeBanish ⟨.player opponent, .pass⟩).toOption
  let [banishedId] ← some (banished.zone (.player opponent .banished)) | none
  let recorded := events.contains (.banished opponent banishedId false (some payer))
  if !fulfills then return recorded && banished.pendingTriggers.isEmpty &&
    controlledPermanentCount banished payer silver.id == 0
  let stacked ← chooseTriggers banished
  let awarded ← runActions stacked passBoth
  return recorded && controlledPermanentCount awarded payer silver.id == 1 &&
    controlledPermanentCount awarded opponent silver.id == 0

#guard [FabCards.DYN.DYN_124_R, FabCards.DYN.DYN_125_Y, FabCards.DYN.DYN_126_B].all fun card =>
  contractReward card (victim .action false (some 1) (some 3)) true == some true &&
    contractReward card (victim .action false (some 2) (some 3)) false == some true

#guard [FabCards.DYN.DYN_127_R, FabCards.DYN.DYN_128_Y, FabCards.DYN.DYN_129_B].all fun card =>
  contractReward card (victim .action false (some 2) (some 3)) true == some true &&
    contractReward card (victim .action false (some 1) (some 3)) false == some true

#guard [FabCards.DYN.DYN_133_R, FabCards.DYN.DYN_134_Y, FabCards.DYN.DYN_135_B].all fun card =>
  contractReward card (victim .action true (some 1) (some 3)) true == some true &&
    contractReward card (victim .action false (some 1) (some 3)) false == some true

#guard [FabCards.DYN.DYN_136_R, FabCards.DYN.DYN_137_Y, FabCards.DYN.DYN_138_B].all fun card =>
  contractReward card (victim .action true (some 1) (some 2)) true == some true &&
    contractReward card (victim .action true (some 1) (some 3)) false == some true &&
    contractReward card (victim .instant false (some 1) none) false == some true

#guard [FabCards.DYN.DYN_139_R, FabCards.DYN.DYN_140_Y, FabCards.DYN.DYN_141_B].all fun card =>
  contractReward card (victim .attackReaction false (some 1) (some 3)) true == some true &&
    contractReward card (victim .defenseReaction false (some 1) (some 3)) true == some true &&
    contractReward card (victim .instant false (some 1) (some 3)) false == some true

#guard [FabCards.DYN.DYN_142_R, FabCards.DYN.DYN_143_Y, FabCards.DYN.DYN_144_B].all fun card =>
  contractReward card (victim .action true (some 1) (some 3) true) true == some true &&
    contractReward card (victim .action true (some 1) (some 3)) false == some true

#guard [FabCards.DYN.DYN_145_R, FabCards.DYN.DYN_146_Y, FabCards.DYN.DYN_147_B].all fun card =>
  contractReward card (victim .action false (some 1) (some 3)) true == some true &&
    contractReward card (victim .action true (some 1) (some 3)) false == some true

private def chainContract (numberOfLinks : Nat) : Option Bool := do
  let one := FabCards.DYN.DYN_124_R
  let two := FabCards.DYN.DYN_144_B
  let top := victim .action false (some 1) (some 3) true
  let start := board [one, two, top]
  let (loaded, _) ← placeCard start opponent .deck top
  let waiting ← readyToHit loaded one
  let stacked ← chooseTriggers waiting
  let banished ← runActions stacked passBoth
  let awarded ← (chooseTriggers banished >>= fun state => runActions state (passBoth ++ passBoth))
  if numberOfLinks == 1 then
    let closed ← runActions awarded passBoth
    let (ready, id) ← placeInHand closed opponent top
    let (after, _, events) ← banishOne ready id false (some payer)
    return closed.combat.isNone && (queueRuleEventTriggers after events (before := some ready)).pendingTriggers.isEmpty
  else
    let (loaded, _) ← placeCard awarded opponent .deck top
    let secondHit ← readyToHit loaded two
    let hitStacked ← chooseTriggers secondHit
    let waiting ← runActions hitStacked passBoth
    let queued := waiting.pendingTriggers.length
    let stacked ← chooseTriggers waiting
    let finished ← runActions stacked (passBoth ++ passBoth)
    return queued == 2 && controlledPermanentCount finished payer silver.id == 3

#guard chainContract 1 == some true
#guard chainContract 2 == some true

private def privacyBoundaries : Option Bool := do
  let attack := FabCards.DYN.DYN_124_R
  let top := victim .action false (some 1) (some 3)
  let onChain ← readyToHit (board [attack, top]) attack
  let (placed, enemy) ← placeInHand onChain opponent top
  let (ready, own) ← placeInHand placed payer top
  let (faceDown, _, downEvents) ← banishOne ready enemy true (some payer)
  let (rival, _, rivalEvents) ← banishOne ready enemy false (some opponent)
  let (self, _, selfEvents) ← banishOne ready own false (some payer)
  let (noActor, _, noActorEvents) ← banishOne ready enemy false
  let (acting, _, valid) ← banishOne ready enemy false (some payer)
  let contracts := fun (s : GameState) (es : List Event) => es.flatMap (contractBanishTriggers ready s)
  return (contracts faceDown downEvents).isEmpty && (contracts rival rivalEvents).isEmpty &&
    (contracts self selfEvents).isEmpty && (contracts noActor noActorEvents).isEmpty &&
    (contracts acting valid).length == 1

#guard privacyBoundaries == some true

end FabTest.ContractSimulations
