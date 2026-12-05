module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures
import FabCards.MON
meta import FabCards.MON

/-! # Monarch generic attacks with live combat conditions -/

namespace FabTest.MonGenericCombatSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) (resources : Nat := 5) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources, actionPoints := 1 }

private def attackCard (name : String) (power : Int) (cost : Nat) (defense : Int := 2) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some defense
               cost := some { actionPoints := 1, resources := cost } } }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def defend (id : ObjId) : Action := ⟨.player opponent, .defendCard id⟩

private def startReaction (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: passBoth)

-- MON245 checks the current power of the attack and its defending cards.
-- An instant activation during the attack can change which responses qualify.
private def confidenceScenario (defenderPower : Int) (boost : Bool) : Option Bool := do
  let card := FabCards.MON.MON_245_R
  let block := attackCard "Test response-enabling block" defenderPower 0
  let handInstant : CardDef :=
    { id := ⟨"simulation-confidence-hand-instant"⟩
      front := { name := "Test defending instant", types := [.instant], cost := some {} } }
  let reaction : CardDef :=
    { id := ⟨"simulation-confidence-reaction"⟩
      front := { name := "Test defending reaction", types := [.defenseReaction], defense := some 1
                 cost := some {} } }
  let gear : CardDef :=
    { id := ⟨"simulation-confidence-instant-ability"⟩
      front := { name := "Test defender instant ability", types := [.equipment], subtypes := [.chest]
                 abilities := [.activated .instant false {} [] none false { body := .nop }] } }
  let (withCard, source) ← placeInHand (table [card, block, handInstant, reaction, gear]) payer card
  let (withBlock, wall) ← placeInHand withCard opponent block
  let (withInstant, instantId) ← placeInHand withBlock opponent handInstant
  let (withReaction, reactionId) ← placeInHand withInstant opponent reaction
  let (ready, gearId) ← placeCard withReaction opponent .chest gear
  let beforeCombat ← runActions ready [play source, ⟨.player payer, .pass⟩]
  let defending ← runActions beforeCombat (⟨.player opponent, .pass⟩ :: passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let defendable ← runActions defending [defend wall]
  let windows ← startReaction defendable
  let activation : Action := ⟨.player payer, .activateAbility live 1 none⟩
  let boosted ← if boost then runActions windows (activation :: passBoth) else some windows
  let held ← runActions boosted [⟨.player payer, .pass⟩]
  let current ← held.combat.bind CombatChain.activeLink?
  let instantPlay : Action := ⟨.player opponent, .playCard instantId⟩
  let instantAbility : Action := ⟨.player opponent, .activateAbility gearId 0 none⟩
  let candidates : List Action := [⟨.player opponent, .playCard instantId⟩,
    ⟨.player opponent, .playCard reactionId⟩, instantAbility]
  let closed ← runActions held ([⟨.player opponent, .pass⟩] ++ passBoth ++ passBoth)
  let expectedPower := if boost then 6 else 4
  let allowed := decide (Int.ofNat expectedPower ≤ defenderPower)
  return !(legalActions ready).contains ⟨.player payer, .activateAbility source 1 none⟩ &&
    (legalActions beforeCombat).contains instantPlay && (legalActions beforeCombat).contains instantAbility &&
    (legalActions windows).contains activation &&
    linkAttackPower held current == expectedPower &&
    candidates.all (fun action => (legalActions held).contains action == allowed &&
      (runActions held [action]).isSome == allowed) &&
    (held.poolOf payer).resources == (if boost then 2 else 5) &&
    !(legalActions closed).contains activation && closed.combat.isNone

#guard [3, 4, 6].all fun defense => [true, false].all fun boost =>
  confidenceScenario defense boost == some true

private def confidenceEarlierLink : Option Bool := do
  let confidence := FabCards.MON.MON_245_R
  let followUp := attackCard "Test follow-up on a restricted chain" 3 0
  let third : PlayerId := ⟨2⟩
  let round := passBoth ++ [⟨.player third, .pass⟩]
  let handInstant : CardDef :=
    { id := ⟨"simulation-confidence-reaction-on-follow-up"⟩
      front := { name := "Test blocked instant on next link", types := [.instant], cost := some {} } }
  let base := table [confidence, followUp, handInstant]
  let multi := { base with config := { format := .upf, mode := .upf 3 }, turnOrder := [payer, opponent, third] }
  let initial := (multi.setLife third 30).setPool payer { resources := 3, actionPoints := 2 }
  let (holding, first) ← placeInHand initial payer confidence
  let (withFollowUp, second) ← placeInHand holding payer followUp
  let (withOpponent, barred) ← placeInHand withFollowUp opponent handInstant
  let (ready, permitted) ← placeInHand withOpponent third handInstant
  let defending ← runActions ready ([play first, ⟨.player payer, .pickHeroTarget opponent⟩] ++ round ++ round)
  let source ← (defending.combat.bind CombatChain.activeLink?).bind (·.attack)
  let reaction ← runActions defending (⟨.player opponent, .defendDone⟩ :: round)
  let resolution ← runActions reaction (round ++ round)
  let next ← runActions resolution ([play second, ⟨.player payer, .pickHeroTarget third⟩] ++ round)
  let activation : Action := ⟨.player payer, .activateAbility source 1 none⟩
  let boosted ← runActions next (activation :: round)
  let waiting ← runActions boosted [⟨.player payer, .pass⟩]
  let thirdPriority ← runActions waiting [⟨.player opponent, .pass⟩]
  let chain ← waiting.combat
  let previous ← chain.links.find? (·.attack == some source)
  let active ← chain.activeLink?
  return previous.defender == opponent && active.defender == third && linkAttackPower waiting previous == 6 &&
    linkAttackPower waiting active == 3 && (waiting.poolOf payer).resources == 0 &&
    (runActions waiting [⟨.player opponent, .playCard barred⟩]).isNone &&
    (runActions thirdPriority [⟨.player third, .playCard permitted⟩]).isSome

#guard confidenceEarlierLink == some true

-- MON246 enables its hit trigger and Dominate when the owner's graveyard
-- contains no attack action cards. The intellect reward expires this turn.
private def nutritionScenario (ownAttack hit : Bool) : Option Bool := do
  let condition := Condition.not_ (.zoneCountGe .controller .graveyard .attackAction 1)
  let attack := FabCards.MON.MON_246_R
  let guardCard := attackCard "Test nutrition defender" 2 0 (if hit then 2 else 6)
  let utility : CardDef :=
    { id := ⟨"simulation-nutrition-graveyard-nonattack"⟩
      front := { name := "Test non-attack in graveyard", types := [.action] } }
  let hero : CardDef :=
    { id := ⟨"simulation-nutrition-hero"⟩
      front := { name := "Test intellect hero", types := [.hero], intellect := some 4, life := some 30 } }
  let (withCard, source) ← placeInHand (table [attack, guardCard, utility, hero]) payer attack
  let (withHero, heroId) ← placeCard withCard payer .hero hero
  let (withGraveyard, _) ← placeCard withHero payer .graveyard (if ownAttack then guardCard else utility)
  let (withOtherGraveyard, _) ← placeCard withGraveyard opponent .graveyard guardCard
  let (holding, wall) ← placeInHand withOtherGraveyard opponent guardCard
  let (ready, another) ← placeInHand holding opponent guardCard
  let attacking ← runActions ready (play source :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let qualifies := evalCondition attacking payer live false condition
  let defending ← runActions attacking (passBoth ++ [defend wall])
  let reactions ← startReaction defending
  let damaged ← runActions reactions passBoth
  let reward := qualifies && hit
  let endState ← if reward then do
      let [trigger] ← some damaged.pendingTriggers | none
      runActions damaged ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
    else some damaged
  return qualifies == !ownAttack && linkHasKeyword attacking link .dominate == qualifies &&
    (legalActions defending).contains (defend another) == ownAttack &&
    damaged.lifeOf opponent == (if hit then 26 else 30) &&
    damaged.pendingTriggers.length == (if reward then 1 else 0) &&
    (endState.characteristics heroId).any (·.intellect == some (if reward then 5 else 4)) &&
    ((endState.expireEffects .thisTurn).characteristics heroId).any (·.intellect == some 4)

#guard [true, false].all fun ownAttack => [true, false].all fun hit =>
  nutritionScenario ownAttack hit == some true

-- MON247 preserves the reveal materials during pitching and pays the cost without moving them.
private def rouseScenario (secondPower : Int) (accept payByPitch : Bool)
    (bonus : Int := 0) : Option Bool := do
  let card := FabCards.MON.MON_247_B
  let sixBase := attackCard "Test six-power reveal candidate" 6 0
  let six := { sixBase with front := { sixBase.front with pitch := some 3 } }
  let addition := attackCard "Test additional reveal candidate" secondPower 0
  let pitchCard : CardDef :=
    { id := ⟨"simulation-nonattack-pitch-for-rouse"⟩
      front := { name := "Test non-attack pitch", types := [.action], pitch := some 3, power := some 20 } }
  let resources := if payByPitch then 0 else 5
  let (holding, source) ← placeInHand (table [card, six, addition, pitchCard] resources) payer card
  let (withFirst, one) ← placeInHand holding payer six
  let (withSecond, two) ← placeInHand withFirst payer addition
  let (ready, pitch) ← placeInHand withSecond payer pitchCard
  let modifier : ContinuousEffect :=
    { id := ready.nextTimestamp, source := two, controller := payer, target := .obj two
      op := .addPower bonus, timestamp := ⟨ready.nextTimestamp⟩ }
  let ready := { ready with activeEffects := [modifier], nextTimestamp := ready.nextTimestamp + 1 }
  let announced ← runActions ready [play source]
  let decideCost : Action := ⟨.player payer, .pickMay accept⟩
  let eligible := decide (13 ≤ 6 + secondPower + bonus)
  let declared ← if eligible then runActions announced [decideCost] else some announced
  let paid ← if payByPitch then runActions declared [⟨.player payer, .pitchCard pitch⟩] else some declared
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let reveal := eligible && accept
  let (completed, events, selectionOk) ← if reveal then do
    let first ← runActions paid [pick (some one)]
    let both ← runActions first [pick (some two)]
    let (resolved, events) ← (step 64 both (pick none)).toOption
    some (resolved, events, (runActions paid [pick none]).isNone &&
      (runActions paid [pick (some pitch)]).isNone &&
      (runActions paid [pick (some source)]).isNone &&
      (runActions first [pick (some one)]).isNone && (runActions first [pick none]).isNone)
  else
    some (paid, [], true)
  let attacking ← runActions completed passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  let defending ← runActions attacking passBoth
  let reactions ← startReaction defending
  let damaged ← runActions reactions passBoth
  let finished ← runActions damaged passBoth
  let published := events.filter (fun | .revealed .. => true | _ => false)
  return (legalActions announced).contains decideCost == eligible && selectionOk &&
    (!payByPitch || (legalActions declared).contains ⟨.player payer, .pitchCard one⟩ == !reveal) &&
    completed.zone (.player payer .hand) == paid.zone (.player payer .hand) &&
    published == (if reveal then [.revealed payer one six.id, .revealed payer two addition.id] else []) &&
    (completed.poolOf payer).resources == (if payByPitch then 0 else 2) &&
    linkAttackPower attacking link == (if reveal then 7 else 0) &&
    linkHasKeyword attacking link .goAgain == reveal &&
    damaged.lifeOf opponent == (if reveal then 23 else 30) &&
    (finished.poolOf payer).actionPoints == (if reveal then 1 else 0)

#guard [6, 7, 8].all fun power => [true, false].all fun accept => [true, false].all fun payByPitch =>
  rouseScenario power accept payByPitch == some true
#guard rouseScenario 6 true true 1 == some true

-- MON248–MON250 compare the defending cards' effective power, including a
-- change after the defense is declared, before granting Go Again.
private def muscleScenario (card : CardDef) (defensePower adjustment : Int) (followUp : Bool := false) : Option Bool := do
  let attackPower ← card.front.power
  let wall := attackCard "Test power-comparison defender" defensePower 0
  let (holding, source) ← placeInHand (table [card, wall]) payer card
  let (ready, blocker) ← placeInHand holding opponent wall
  let defending ← runActions ready (play source :: (passBoth ++ passBoth))
  let blocked ← runActions defending [defend blocker]
  let link ← blocked.combat.bind CombatChain.activeLink?
  let [id] ← some link.defending | none
  let effect : ContinuousEffect :=
    { id := blocked.nextTimestamp, source := id, controller := opponent, target := .obj id
      op := .addPower adjustment, duration := .thisChainLink, timestamp := ⟨blocked.nextTimestamp⟩ }
  let evaluated := { blocked with activeEffects := effect :: blocked.activeEffects }
  let supportingAbility := Ability.static_ none .self_ (.addPowerWithKeyword .goAgain 1)
  let modified := if followUp then { evaluated with combat := evaluated.combat.map (fun chain =>
    chain.updateActiveLink fun link => { link with grantedAbilities := supportingAbility :: link.grantedAbilities }) }
    else evaluated
  let active ← modified.combat.bind CombatChain.activeLink?
  let qualifies := linkHasKeyword modified active .goAgain
  let reactions ← startReaction modified
  let damaged ← runActions reactions passBoth
  let resolved ← runActions damaged passBoth
  return qualifies == decide (defensePower + adjustment < attackPower) &&
    damaged.lifeOf opponent == 32 - attackPower - (if qualifies && followUp then 1 else 0) &&
    (resolved.poolOf payer).actionPoints == (if qualifies then 1 else 0)

#guard [FabCards.MON.MON_248_R, FabCards.MON.MON_249_Y, FabCards.MON.MON_250_B].all fun card =>
  let power := card.front.power.getD 0
  muscleScenario card (power - 1) 0 == some true &&
  muscleScenario card (power - 1) 1 == some true &&
  muscleScenario card power (-1) == some true &&
  muscleScenario card (power + 1) 0 == some true &&
  muscleScenario card (power - 1) 0 true == some true &&
  muscleScenario card power 0 true == some true

-- Seek Enlightenment moves the hitting attack to Soul before chain-link resolution.
private def departedGoAgainScenario (card : CardDef) (strongDefender strongPitch goAgain : Bool) : Option Bool := do
  let power ← card.front.power
  let prepare := FabCards.MON.MON_081_R
  let wall := attackCard "Defender for the departing attack" (if strongDefender then power + 3 else 1) 0
  let fuel := attackCard "Previously pitched attack" (if strongPitch then power + 1 else power) 0
  let (withSetup, setupId) ← placeInHand (table [prepare, card, wall, fuel]) payer prepare
  let (holding, attack) ← placeInHand withSetup payer card
  let (withWall, blocker) ← placeInHand holding opponent wall
  let (ready, _) ← placeCard withWall payer .pitch fuel
  let prepared ← runActions ready (play setupId :: passBoth)
  let defending ← runActions prepared (play attack :: passBoth ++ passBoth)
  let blocked ← runActions defending [defend blocker]
  let damaged ← runActions blocked (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let [trigger] ← some damaged.pendingTriggers | none
  let moved ← runActions damaged ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let link ← moved.combat.bind CombatChain.activeLink?
  let settled ← runActions moved passBoth
  return (moved.zone (.player payer .soul)).any (fun id => (moved.cardDefOf? id).any (·.id == card.id)) &&
    linkHasKeyword moved link .goAgain == goAgain &&
    (settled.poolOf payer).actionPoints == (if goAgain then 1 else 0)

#guard departedGoAgainScenario FabCards.MON.MON_248_R false false true == some true
#guard departedGoAgainScenario FabCards.MON.MON_248_R true false false == some true
#guard departedGoAgainScenario FabCards.MON.MON_293_R false true true == some true
#guard departedGoAgainScenario FabCards.MON.MON_293_R false false false == some true

end FabTest.MonGenericCombatSimulations
