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

private def atLeastAsStrong (state : GameState) (link : ChainLink) : Bool :=
  link.defending.any fun id => (objEffectivePower state id).any fun power =>
    Int.ofNat (linkAttackPower state link) ≤ power

-- MON245 checks the current power of the attack and its defending cards.
-- An instant activation during the attack can change which responses qualify.
private def confidenceScenario (defenderPower : Int) (boost : Bool) : Option Bool := do
  let base := attackCard "Test response-restricting attack" 4 0
  let card := { base with front := { base.front with abilities :=
    [.activated .instant false { resources := 3 } [] none false
      { body := .grant .self_ (.addPower (.const 2)) .thisChainLink }] } }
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
  let defending ← runActions ready (play source :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let defendable ← runActions defending [defend wall]
  let windows ← startReaction defendable
  let activation : Action := ⟨.player payer, .activateAbility live 0 none⟩
  let boosted ← if boost then runActions windows (activation :: passBoth) else some windows
  let held ← runActions boosted [⟨.player payer, .pass⟩]
  let current ← held.combat.bind CombatChain.activeLink?
  let restricted := !atLeastAsStrong held current
  let candidates : List Action := [⟨.player opponent, .playCard instantId⟩,
    ⟨.player opponent, .playCard reactionId⟩,
    ⟨.player opponent, .activateAbility gearId 0 none⟩]
  let attempts := if restricted then [] else (legalActions held).filter candidates.contains
  let closed ← runActions held ([⟨.player opponent, .pass⟩] ++ passBoth ++ passBoth)
  let expectedPower := if boost then 6 else 4
  return !(legalActions ready).contains ⟨.player payer, .activateAbility source 0 none⟩ &&
    (legalActions windows).contains activation &&
    linkAttackPower held current == expectedPower &&
    restricted == decide (defenderPower < Int.ofNat expectedPower) &&
    candidates.all (legalActions held).contains &&
    attempts.length == (if restricted then 0 else 3) &&
    attempts.all (fun action => (runActions held [action]).isSome) &&
    (held.poolOf payer).resources == (if boost then 2 else 5) &&
    !(legalActions closed).contains activation && closed.combat.isNone

#guard [3, 4, 6].all fun defense => [true, false].all fun boost =>
  confidenceScenario defense boost == some true

-- MON246 enables its hit trigger and Dominate when the owner's graveyard
-- contains no attack action cards. The intellect reward expires this turn.
private def nutritionScenario (ownAttack hit : Bool) : Option Bool := do
  let condition := Condition.not_ (.zoneCountGe .controller .graveyard .attackAction 1)
  let bounty := Effect.grant (.hero .controller) (.addIntellect 1) .thisTurn
  let base := attackCard "Test graveyard-sensitive attack" 6 2 3
  let attack := { base with front := { base.front with abilities :=
    [.triggered .onHit false none (some condition) { body := bounty }] } }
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
  let armed := if qualifies then
    applyChainLinkMod attacking payer live [] (.obj .currentAttack) (.grantKeyword .dominate) .thisChainLink
    else attacking
  let defending ← runActions armed (passBoth ++ [defend wall])
  let reactions ← startReaction defending
  let damaged ← runActions reactions passBoth
  let reward := qualifies && hit
  let endState ← if reward then do
      let [trigger] ← some damaged.pendingTriggers | none
      runActions damaged ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
    else some damaged
  return qualifies == !ownAttack && (legalActions defending).contains (defend another) == ownAttack &&
    damaged.lifeOf opponent == (if hit then 26 else 30) &&
    damaged.pendingTriggers.length == (if reward then 1 else 0) &&
    (endState.characteristics heroId).any (·.intellect == some (if reward then 5 else 4)) &&
    ((endState.expireEffects .thisTurn).characteristics heroId).any (·.intellect == some 4)

#guard [true, false].all fun ownAttack => [true, false].all fun hit =>
  nutritionScenario ownAttack hit == some true

-- MON247 reveals multiple distinct attack actions without moving them.
-- Their total must reach thirteen power and declining leaves base power zero.
private def rouseScenario (secondPower : Int) (accept invalid : Bool) : Option Bool := do
  let card := attackCard "Test combined reveal attack" 0 3
  let six := attackCard "Test six-power reveal candidate" 6 0
  let addition := attackCard "Test additional reveal candidate" secondPower 0
  let (holding, source) ← placeInHand (table [card, six, addition]) payer card
  let (withFirst, one) ← placeInHand holding payer six
  let (ready, two) ← placeInHand withFirst payer addition
  let (announced, _) ← applyFrame ready (play source)
  let selected := if !accept then [] else if invalid then [one, one, two] else [one, two]
  let hand := announced.zone (.player payer .hand)
  let eligible := selected == selected.eraseDups && selected.all fun id =>
    hand.contains id && (announced.objectFace? id).any (cardFaceMatches .attackAction)
  let total := (selected.filterMap (objEffectivePower announced)).sum
  if accept && (!eligible || total < 13) then
    return invalid || 6 + secondPower < 13
  else
    let events := selected.filterMap fun id =>
      (announced.cardDefOf? id).map fun face => Event.revealed payer id face.id
    let (paid, published) ← (advance 64 announced events).toOption
    let attacking ← runActions paid passBoth
    let link ← attacking.combat.bind CombatChain.activeLink?
    let live ← link.attack
    let armed := if accept then
      applyChainLinkMod
        (applyChainLinkMod attacking payer live [] (.obj .currentAttack) (.addPower (.const 7)) .thisChainLink)
        payer live [] (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink
      else attacking
    let defending ← runActions armed passBoth
    let reactions ← startReaction defending
    let damaged ← runActions reactions passBoth
    let finished ← runActions damaged passBoth
    return paid.zone (.player payer .hand) == hand && published == events &&
      events.length == (if accept then 2 else 0) && (paid.poolOf payer).resources == 2 &&
      damaged.lifeOf opponent == (if accept then 23 else 30) &&
      (finished.poolOf payer).actionPoints == (if accept then 1 else 0)

#guard [6, 7, 8].all fun power => [true, false].all fun accept => [true, false].all fun invalid =>
  rouseScenario power accept invalid == some true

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
