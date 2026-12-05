module

import FabCards.CRU
meta import FabCards.CRU

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Crucible of War Mechanologist rule simulations -/

namespace FabTest.CruMechanologistSimulations

open Fab FabTest.CruSimulationFixtures

private def boostBoard (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer
    { actionPoints := 1, resources := 4 }

private def boostingAttack (name : String) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack]
               supertypes := [.class_ .mechanologist], power := some 1
               cost := some { actionPoints := 1 }, keywords := [.boost, .goAgain] } }

private def deckCard (name : String) (classType : Supertype) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], supertypes := [classType] } }

private def payBoost (state : GameState) (attackId : ObjId) :
    Option (GameState × List Event) := do
  let choosing ← runActions state [⟨.player payer, .playCard attackId⟩]
  (step 64 choosing ⟨.player payer, .pickMay true⟩).toOption

private def finishPaidAttack (state : GameState) : Option GameState :=
  runActions state (passBoth ++ passBoth ++
    (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth)))

private def steam (state : GameState) (source : ObjId) : Nat :=
  ((state.obj? source).map (·.counterCount .steam)).getD 0

private def loadSteam (resources : Nat) : Ability :=
  .activated .action false { actionPoints := 1, resources } [] none true
    { body := .ifThen (.sourceCounterLt .steam 1)
        (.prim (.addCounter .self_ .steam (.const 1))) .nop }

-- CRU101 needs a paid steam attack, with its base plus boosts counted from the
-- current combat chain (CR 5.2, 7.1, 7.7, 8.3.9).
private def chainBoostsSince (state : GameState) (start : Nat) : Nat :=
  state.boostsThisTurn.count payer - start

private def chainBoostWeaponScenario : Option Bool := do
  let cannon : CardDef :=
    { id := ⟨"simulation-chain-boost-weapon"⟩
      front := { name := "Test chain boost weapon", types := [.weapon], subtypes := [.gun, .twoHanded]
                 power := some 1, abilities := [
                   .activated .action true { actionPoints := 1 }
                     [{ cost := .removeCounters .steam 1 }] none false { body := .prim .weaponAttack },
                   loadSteam 2] } }
  let attack := boostingAttack "simulation-weapon-boost-opener"
  let matching := deckCard "Test Mechanologist payment" (.class_ .mechanologist)
  let other := deckCard "Test non-Mechanologist payment" .generic
  let (armed, cannonId) ← placeCard (boostBoard [cannon, attack, matching, other])
    payer .weapon cannon
  let (firstHand, attackId) ← placeInHand armed payer attack
  let (secondHand, otherAttackId) ← placeInHand firstHand payer attack
  let (deck1, _) ← placeCard secondHand payer .deck other
  let (deck2, _) ← placeCard deck1 payer .deck matching
  let (ready, _) ← placeCard deck2 payer .deck matching
  let (prior, _, priorEvents) := applyBoost ready payer false
  let load : Action := ⟨.player payer, .activateAbility cannonId 1 none⟩
  let loaded ← runActions prior (load :: passBoth)
  let loadedAgain ← runActions loaded (load :: passBoth)
  let start := loaded.boostsThisTurn.count payer
  let (paidFirst, firstEvents) ← payBoost loaded attackId
  let first ← finishPaidAttack paidFirst
  let (paidSecond, secondEvents) ← payBoost first otherAttackId
  let second ← finishPaidAttack paidSecond
  let shoot : Action := ⟨.player payer, .attackWeapon cannonId⟩
  let announced ← runActions second (shoot :: (passBoth ++ passBoth))
  let count := chainBoostsSince announced start
  let shot := applyChainLinkMod announced payer cannonId [] (.obj .currentAttack)
    (.addPower (.const count)) .thisChainLink
  let resolved ← runActions shot (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))
  let link ← resolved.combat.bind CombatChain.activeLink?
  let funded := resolved.setPool payer { actionPoints := 1 }
  let reloaded := updateSingleObject funded cannonId (·.addCounterVal .steam 1)
  let closed := (closeCombatChainStep resolved).1
  return !canAttackWithWeapon prior payer cannonId && steam loaded cannonId == 1 &&
    (loaded.poolOf payer).resources == 2 && (loaded.poolOf payer).actionPoints == 1 &&
    steam loadedAgain cannonId == 1 && (loadedAgain.poolOf payer).resources == 0 &&
    priorEvents.contains (.boosted payer) && firstEvents.contains (.boosted payer) &&
    secondEvents.contains (.boosted payer) && count == 2 && start == 1 &&
    link.damageDealt == 3 && steam resolved cannonId == 0 &&
    !canAttackWithWeapon reloaded payer cannonId &&
    chainBoostsSince closed (closed.boostsThisTurn.count payer) == 0

#guard chainBoostWeaponScenario == some true

-- CRU102 pays destruction for an effect that repeats for every boost this
-- turn, with no priority between drawing and returning a hand card (CR 3.7, 5.2, 6.7, 8.3.9).
private def resolveBoostLoot (state : GameState) (returned : CardId) :
    Option (GameState × ObjId) := do
  let [trigger] ← some state.pendingTriggers | none
  let drawn ← runActions state ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let hand := Zone.player payer .hand
  let selected ← (drawn.zone hand).find? (fun id => (drawn.cardDefOf? id).any (·.id == returned))
  let picked ← runActions drawn [⟨.player payer, .handToDeckPick selected⟩]
  let top ← (picked.zone (.player payer .deck)).head?
  if (picked.cardDefOf? top).any (·.id == returned) then some (picked, top) else none

private def boostLootScenario : Option Bool := do
  let head := FabCards.CRU.CRU_102
  let attack := boostingAttack "simulation-loot-boost-attack"
  let matching := deckCard "Test card to banish first" (.class_ .mechanologist)
  let held := deckCard "Test original hand card" .generic
  let firstDraw := deckCard "Test first draw" .generic
  let secondDraw := deckCard "Test second draw" .generic
  let (equipped, headId) ←
    placeCard (boostBoard [head, attack, matching, held, firstDraw, secondDraw]) payer .head head
  let (withHeld, _) ← placeInHand equipped payer held
  let (withAttack, firstId) ← placeInHand withHeld payer attack
  let (withAttacks, secondId) ← placeInHand withAttack payer attack
  let (bottom, _) ← placeCard withAttacks payer .deck secondDraw
  let (middle, _) ← placeCard bottom payer .deck firstDraw
  let (ready, _) ← placeCard middle payer .deck matching
  let sacrificed ← runActions ready [⟨.player payer, .activateAbility headId 0 none⟩]
  let watching ← runActions sacrificed passBoth
  let (beforeFirst, _) ← payBoost watching firstId
  let (afterLoot, returned) ← resolveBoostLoot beforeFirst held.id
  let first ← finishPaidAttack afterLoot
  let (beforeSecond, events) ← payBoost first secondId
  let (afterSecond, _) ← resolveBoostLoot beforeSecond secondDraw.id
  let (completed, _) ←
    (advance 64 { afterSecond with pending := [.endTurnCleanup payer] } []).toOption
  let banished := Zone.player payer .banished
  let hand := Zone.player payer .hand
  return (arcaneBarrierEffects ready payer).any (·.action == .arcaneBarrierPrevent 2) &&
    (arcaneBarrierEffects watching payer).isEmpty &&
    watching.locate headId == none && (watching.poolOf payer).actionPoints == 1 &&
    beforeFirst.pendingTriggers.length == 1 && beforeSecond.pendingTriggers.length == 1 &&
    beforeSecond.boostsThisTurn.count payer == 2 && events.contains (.boosted payer) &&
    !(beforeSecond.zone (.player payer .deck)).contains returned &&
    (beforeSecond.zone banished).any (fun id => (beforeSecond.cardDefOf? id).any (·.id == held.id)) &&
    ((afterSecond.zone hand).filterMap fun id => (afterSecond.cardDefOf? id).map (·.id)) ==
      [firstDraw.id] && completed.delayedTriggers.isEmpty

#guard boostLootScenario == some true

-- A zero-defense equipment can fulfill Meganetic Shockwave's requirement.
private def compulsoryEquipmentScenario (firstEquipmentUsed : Bool) (extraBoosts : Nat) :
    Option Bool := do
  let booster := boostingAttack "simulation-equipment-count-boost"
  let payment := deckCard "Test boost payment" (.class_ .mechanologist)
  let shock := FabCards.CRU.CRU_103_B
  let armor (name : String) (slot : Subtype) (defense : Int) : CardDef :=
    { id := ⟨name⟩
      front := { name, types := [.equipment], subtypes := [slot], defense := some defense } }
  let first := armor "Test previously used armor" .chest 1
  let empty := armor "Test zero-defense armor" .head 0
  let hand : CardDef :=
    { id := ⟨"simulation-equipment-test-hand"⟩
      front := { name := "Test hand defense", types := [.action], defense := some 2 } }
  let initial := boostBoard [booster, payment, shock, first, empty, hand]
  let (withBooster, boosterId) ← placeInHand initial payer booster
  let (withShock, shockId) ← placeInHand withBooster payer shock
  let (withArmor, firstId) ← placeCard withShock opponent .chest first
  let (withZero, zeroId) ← placeCard withArmor opponent .head empty
  let (armed, handId) ← placeInHand withZero opponent hand
  let (prepared, boosters) ← (List.range extraBoosts).foldlM (fun (state, ids) _ => do
    let (state, id) ← placeInHand state payer booster
    let (state, _) ← placeCard state payer .deck payment
    some (state, id :: ids)) (armed, [])
  let (ready, _) ← placeCard prepared payer .deck payment
  let (paid, _) ← payBoost ready boosterId
  let firstDefend ← runActions paid (passBoth ++ passBoth)
  let firstActions : List Action := (if firstEquipmentUsed then
    [⟨.player opponent, .defendCard firstId⟩] else []) ++
    (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))
  let opened ← runActions firstDefend firstActions
  let prior ← boosters.foldlM (fun state id => do
    let (paid, _) ← payBoost state id
    finishPaidAttack paid) opened
  let defending ← runActions prior (⟨.player payer, .playCard shockId⟩ :: (passBoth ++ passBoth))
  let done : Action := ⟨.player opponent, .defendDone⟩
  let handBlock : Action := ⟨.player opponent, .defendCard handId⟩
  let headBlock : Action := ⟨.player opponent, .defendCard zeroId⟩
  let chestBlock : Action := ⟨.player opponent, .defendCard firstId⟩
  let unrestricted := legalFrameActions defending
  let noCurrentBoosts := { defending with boostsOnChain := [opponent] }
  let capped := { defending with combat := defending.combat.map (·.updateActiveLink fun link =>
    { link with grantedAbilities := [.static_ none .self_ (.nonBlockDefenseLimit 1)] }) }
  let cappedOptions := legalFrameActions capped
  let cappedAfterArmor ← runActions capped [headBlock]
  let withHand ← runActions defending [handBlock]
  let withArmor ← runActions withHand [headBlock]
  let needsChest := !firstEquipmentUsed && extraBoosts > 0
  let complete ← if needsChest then runActions withArmor [chestBlock] else some withArmor
  let finished ← runActions complete [done]
  return defending.boostsOnChain.count payer == extraBoosts + 1 &&
    !unrestricted.contains done && (applyFrame defending done).isNone &&
    (runActions defending [done]).isNone &&
    unrestricted.contains chestBlock == !firstEquipmentUsed &&
    (legalFrameActions noCurrentBoosts).contains done &&
    !cappedOptions.contains handBlock && (applyFrame capped handBlock).isNone &&
    cappedOptions.contains headBlock && (legalFrameActions cappedAfterArmor).contains done &&
    !(legalFrameActions withHand).contains done &&
    (legalFrameActions withArmor).contains done == !needsChest &&
    finished.pending.head? == some (.priority payer 0)

#guard compulsoryEquipmentScenario true 0 == some true
#guard compulsoryEquipmentScenario false 0 == some true
#guard compulsoryEquipmentScenario true 2 == some true
#guard compulsoryEquipmentScenario false 2 == some true

private def resolveSteamTrigger (state : GameState) (controller : PlayerId := payer) :
    Option GameState := do
  if state.pendingTriggers.isEmpty then return state
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart controller⟩,
    ⟨.player controller, .pickTrigger trigger.id⟩] ++ passBoth)

private def dealToDome (state : GameState) (source : ObjId) (target : PlayerId)
    (kind : DamageKind) (amount : Nat) (choose : Option Nat := none) : Option GameState := do
  let damage := Effect.prim (.dealDamage kind (.seated target) (.const amount))
  let (offered, _) ← (advance 64 { state with
    pending := [.run payer source false [] [damage], .flushTriggers, .priority payer 0] } []).toOption
  let settled ← match choose with
    | none => some offered
    | some id => runActions offered [⟨.player target, .pickReplacement (some id)⟩]
  resolveSteamTrigger settled

-- Absorption Dome enters with the whole-turn Boost count and spends only counters it can remove.
private def steamPreventionScenario (boosts : Nat) : Option Bool := do
  let shield := FabCards.CRU.CRU_104_Y
  let payment := deckCard "Test shield boost payment" (.class_ .mechanologist)
  let prepared ← (List.replicate boosts payment).foldlM (fun state card =>
    (placeCard state payer .deck card).map Prod.fst) (boostBoard [shield, payment])
  let boosted := (List.range boosts).foldl (fun state _ => (applyBoost state payer false).1) prepared
  let (ready, id) ← placeInHand (closeCombatChainStep boosted).1 payer shield
  let placed ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let arena := Zone.player payer .permanent
  let source ← (placed.zone arena).head?
  let installed ← resolveSteamTrigger placed
  let afterOther ← dealToDome installed source opponent .arcane 2
  let afterLifeLoss := (execPrim afterOther payer source [] (.loseLife .controller (.const 1))).1
  let physical ← dealToDome afterLifeLoss source payer .physical 1
  let arcane ← dealToDome physical source payer .arcane 4
  let after ← dealToDome arcane source payer .generic 2
  let (otherFirst, steamFirst) ← if boosts == 0 then some (installed, installed) else do
    let withOtherShield := (execPrim installed payer source []
      (.preventDamageOnce .controller (.const 1))).1
    let effects := activeDamageReplacements withOtherShield payer
    let fixed ← effects.find? (·.action == .fixedPrevent 1)
    let dome ← effects.find? (·.action == .counterPrevent .steam boosts)
    let otherFirst ← dealToDome withOtherShield source payer .physical 1 (some fixed.id)
    let steamFirst ← dealToDome withOtherShield source payer .physical 1 (some dome.id)
    some (otherFirst, steamFirst)
  return steam placed source == boosts && steam afterLifeLoss source == boosts &&
    (installed.zone arena).isEmpty == (boosts == 0) &&
    afterOther.lifeOf opponent == 28 && afterLifeLoss.lifeOf payer == 29 &&
    steam physical source == boosts - 1 &&
    physical.lifeOf payer == (if boosts == 0 then 28 else 29) &&
    arcane.lifeOf payer == 24 + Int.ofNat boosts && (arcane.zone arena).isEmpty &&
    after.lifeOf payer == arcane.lifeOf payer - 2 &&
    otherFirst.lifeOf payer == 30 && steam otherFirst source == boosts &&
    steamFirst.lifeOf payer == 30 && steam steamFirst source == boosts - 1 &&
    steamFirst.activeReplacements.length == (if boosts == 0 then 0 else 1)

#guard steamPreventionScenario 0 == some true
#guard steamPreventionScenario 1 == some true
#guard steamPreventionScenario 3 == some true

private def combatDomeScenario : Option Bool := do
  let dome := FabCards.CRU.CRU_104_Y
  let attack : CardDef :=
    { id := ⟨"dome-combat-attack"⟩
      front := { name := "Test attack", types := [.action], subtypes := [.attack],
                 cost := some { actionPoints := 1 }, power := some 3 } }
  let (installed, source) ← placeCard (boostBoard [dome, attack]) opponent .permanent dome
  let charged := updateSingleObject installed source (·.addCounterVal .steam 1)
  let (ready, attackId) ← placeInHand charged payer attack
  let defending ← runActions ready (⟨.player payer, .playCard attackId⟩ :: passBoth ++ passBoth)
  let damaged ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let link ← damaged.combat.bind CombatChain.activeLink?
  let settled ← resolveSteamTrigger damaged opponent
  return damaged.pendingTriggers.map (·.source) == [source] &&
    link.damageDealt == 2 && settled.lifeOf opponent == 28 &&
    (settled.zone (.player opponent .permanent)).isEmpty

#guard combatDomeScenario == some true

private def startingEmptyDomeScenario : Option Bool := do
  let dome := FabCards.CRU.CRU_104_Y
  let (installed, source) ← placeCard (boostBoard [dome]) payer .permanent dome
  let (ordering, _) ← (advance 64 { installed with turn := 1, pending := [.startPhaseWork payer] } []).toOption
  let [trigger] ← some ordering.pendingTriggers | none
  let settled ← runActions ordering [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩]
  return trigger.source == source && (settled.zone (.player payer .permanent)).isEmpty

#guard startingEmptyDomeScenario == some true

-- Plasma Purifier consumes its activation cost and reuses its persistent, targeted power effect.
private def pistolBuffScenario : Option Bool := do
  let purifier := FabCards.CRU.CRU_105_R
  let arm (name : String) (subtype : Subtype) (kind : Supertype) : CardDef :=
    { id := ⟨name⟩
      front := { name, types := [.weapon], subtypes := [subtype], supertypes := [kind]
                 power := some 2, keywords := [.goAgain]
                 abilities := [.activated .action false { actionPoints := 1 } [] none false
                   { body := .prim .weaponAttack }] } }
  let pistol := arm "Test Mechanologist pistol" .pistol (.class_ .mechanologist)
  let rifle := arm "Test non-pistol" .gun (.class_ .mechanologist)
  let generic := arm "Test generic pistol" .pistol .generic
  let initial := boostBoard [purifier, pistol, rifle, generic]
  let (armed, pistolId) ← placeCard initial payer .weapon pistol
  let (withRifle, rifleId) ← placeCard armed payer .weapon rifle
  let (withGeneric, genericId) ← placeCard withRifle payer .weapon generic
  let (withEnemy, enemyId) ← placeCard withGeneric opponent .weapon pistol
  let (ready, itemId) ← placeInHand withEnemy payer purifier
  let entered ← runActions ready (⟨.player payer, .playCard itemId⟩ :: passBoth)
  let source ← (entered.zone (.player payer .permanent)).head?
  let load : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let spend (target : ObjId) : Action := ⟨.player payer, .activateAbility source 1 (some target)⟩
  let withPoint := entered.setPool payer { actionPoints := 1, resources := 2 }
  let charged ← runActions withPoint (load :: passBoth)
  let stillOne ← runActions charged (load :: passBoth)
  let paying ← runActions charged [spend pistolId]
  let spent ← runActions paying passBoth
  let reloaded ← runActions spent (load :: passBoth)
  let shot (state : GameState) : Option GameState := do
    let declared ← runActions state [⟨.player payer, .attackWeapon pistolId⟩]
    finishPaidAttack declared
  let first ← shot spent
  let second ← shot first
  let power (s : GameState) := (s.combat.bind CombatChain.activeLink?).map (linkAttackPower s)
  return !((legalActions withPoint).contains (spend pistolId)) && steam charged source == 1 &&
    steam stillOne source == 1 && (stillOne.poolOf payer).resources == 0 &&
    steam paying source == 0 && (paying.poolOf payer).actionPoints == 0 &&
    (spent.poolOf payer).actionPoints == 1 && steam reloaded source == 1 &&
    !((legalActions reloaded).contains (spend pistolId)) &&
    ((legalActions charged).contains (spend pistolId)) &&
    [rifleId, genericId, enemyId].all (fun id => (runActions charged [spend id]).isNone) &&
    power first == some 3 && power second == some 3 &&
    objEffectivePower (spent.expireEffects .thisTurn) pistolId == some 2

#guard pistolBuffScenario == some true

-- CRU106–CRU111 wait for a paid boost on the same chain, even when that
-- boost does not grant Go Again (CR 6.6, 7.5, 7.7, 8.3.9).
private def applyBoostFollowup (state : GameState) (source : ObjId) (mod : ContinuousMod)
    (waiting : Bool) (events : List Event) : GameState × Bool :=
  let sameChain := state.combat.any fun chain => chain.links.any (·.attack == some source)
  if waiting && sameChain && events.contains (.boosted payer) then
    (applyChainLinkMod state payer source [] (.obj .currentAttack) mod .thisChainLink, false)
  else (state, waiting && sameChain)

private def boostFollowupScenario (cost power : Nat) (dominate hits closeFirst : Bool) :
    Option Bool := do
  let base := boostingAttack "simulation-hit-boost-handoff"
  let opener := { base with front := { base.front with
    power := some power, cost := some { actionPoints := 1, resources := cost } } }
  let next := boostingAttack "simulation-boost-handoff-recipient"
  let nonMechanologist := deckCard "Test unsuccessful boost" .generic
  let mechanologist := deckCard "Test successful boost" (.class_ .mechanologist)
  let modifier := if dominate then ContinuousMod.grantKeyword .dominate else .addPower (.const 3)
  let withResources := boostBoard [opener, next, nonMechanologist, mechanologist]
  let (withOpener, openerId) ← placeInHand withResources payer opener
  let (withSkip, skipId) ← placeInHand withOpener payer next
  let (withFirst, firstId) ← placeInHand withSkip payer next
  let (withSecond, secondId) ← placeInHand withFirst payer next
  let (withLastDeck, _) ← placeCard withSecond payer .deck mechanologist
  let (withDeck, _) ← placeCard withLastDeck payer .deck nonMechanologist
  let (ready, _) ← placeCard withDeck payer .deck mechanologist
  let shielded := if hits then ready else
    (execPrim ready opponent openerId [] (.preventDamageOnce .controller (.const power))).1
  let (paidOpener, _) ← payBoost shielded openerId
  let finished ← finishPaidAttack paidOpener
  let sourceLink ← finished.combat.bind CombatChain.activeLink?
  let source ← sourceLink.attack
  let board := if closeFirst then (closeCombatChainStep finished).1 else finished
  let choosing ← runActions board [⟨.player payer, .playCard skipId⟩]
  let (skippedPay, skippedEvents) ← (step 64 choosing ⟨.player payer, .pickMay false⟩).toOption
  let skipped ← finishPaidAttack skippedPay
  let (unmodified, pending) := applyBoostFollowup skipped source modifier sourceLink.hit skippedEvents
  let skippedLink ← unmodified.combat.bind CombatChain.activeLink?
  let (paidFirst, firstEvents) ← payBoost unmodified firstId
  let firstDefense ← runActions paidFirst (passBoth ++ passBoth)
  let (boosted, remaining) := applyBoostFollowup firstDefense source modifier pending firstEvents
  let firstLink ← boosted.combat.bind CombatChain.activeLink?
  let first ← runActions boosted
    (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))
  let (paidSecond, secondEvents) ← payBoost first secondId
  let secondDefense ← runActions paidSecond (passBoth ++ passBoth)
  let (second, _) := applyBoostFollowup secondDefense source modifier remaining secondEvents
  let secondLink ← second.combat.bind CombatChain.activeLink?
  let expected := hits && !closeFirst
  return sourceLink.hit == hits && sourceLink.damageDealt == (if hits then power else 0) &&
    (finished.poolOf payer).resources == 4 - cost &&
    !skippedEvents.contains (.boosted payer) && pending == expected &&
    linkAttackPower unmodified skippedLink == 1 &&
    firstEvents.contains (.boosted payer) && secondEvents.contains (.boosted payer) &&
    linkHasKeyword boosted firstLink .dominate == (dominate && expected) &&
    linkAttackPower boosted firstLink == (if expected && !dominate then 4 else 1) &&
    !remaining && !linkHasKeyword second secondLink .dominate && linkAttackPower second secondLink == 1

#guard boostFollowupScenario 1 4 true true false == some true
#guard boostFollowupScenario 1 3 true true false == some true
#guard boostFollowupScenario 1 2 true true false == some true
#guard boostFollowupScenario 1 4 true false false == some true
#guard boostFollowupScenario 1 4 true true true == some true
#guard boostFollowupScenario 2 4 false true false == some true
#guard boostFollowupScenario 2 3 false true false == some true
#guard boostFollowupScenario 2 2 false true false == some true
#guard boostFollowupScenario 2 4 false false false == some true
#guard boostFollowupScenario 2 4 false true true == some true

-- CRU112–CRU114 count paid boosts on the current chain rather than all
-- successful or previous-chain boosts (CR 7.5, 7.7, 8.3.9).
private def chainBoostPowerScenario (power : Int) : Option Bool := do
  let attack : CardDef :=
    { id := ⟨"simulation-chain-boost-power-attack"⟩
      front := { name := "Test high chain attack", types := [.action], subtypes := [.attack]
                 power := some power, cost := some { actionPoints := 1, resources := 2 } } }
  let opener := boostingAttack "simulation-chain-boost-power-opener"
  let candidate := deckCard "Test paid non-matching boost" .generic
  let initial := boostBoard [attack, opener, candidate]
  let (withOpener, openerId) ← placeInHand initial payer opener
  let (withAttack, attackId) ← placeInHand withOpener payer attack
  let (withFirst, _) ← placeCard withAttack payer .deck candidate
  let (ready, _) ← placeCard withFirst payer .deck candidate
  let (prior, _, _) := applyBoost ready payer false
  let initialCount := prior.boostsThisTurn.count payer
  let (paid, _) ← payBoost prior openerId
  let openChain ← finishPaidAttack paid
  let closed := (closeCombatChainStep openChain).1
  let prepare (board : GameState) (start : Nat) : Option (Nat × Nat) := do
    let defending ← runActions board (⟨.player payer, .playCard attackId⟩ :: (passBoth ++ passBoth))
    let boostCount := chainBoostsSince defending start
    let changed := applyChainLinkMod defending payer attackId [] (.obj .currentAttack)
      (.addPower (.const boostCount)) .thisChainLink
    let link ← changed.combat.bind CombatChain.activeLink?
    return (link.linkId.n, linkAttackPower changed link)
  let sameChain ← prepare openChain initialCount
  let fresh ← prepare closed (closed.boostsThisTurn.count payer)
  return initialCount == 1 && sameChain == (2, (power + 1).toNat) && fresh == (1, power.toNat)

#guard chainBoostPowerScenario 5 == some true
#guard chainBoostPowerScenario 4 == some true
#guard chainBoostPowerScenario 3 == some true

-- Opt counts paid Boosts across closed links and reveals the resulting top card.
private def optItemScenario (workshop : CardDef) (cost : Nat) (boosted : Bool) : Option Bool := do
  let item : CardDef :=
    { id := ⟨"simulation-opt-eligible-item"⟩
      front := { name := "Test item", types := [.action], subtypes := [.item]
                 supertypes := [.class_ .mechanologist], cost := some { resources := cost }
                 entryCounters := [(.steam, 1)]
                 abilities := [.triggered .onEnterArena false none none {
                   body := .prim (.addCounter .self_ .steam (.const 1)) }] } }
  let plain := deckCard "Test unrelated top card" .generic
  let bottom := deckCard "Test hidden third card" .generic
  let payment := deckCard "Test counted boost card" (.class_ .mechanologist)
  let base := boostBoard [item, plain, bottom, payment, workshop]
  let (withBottom, bottomId) ← placeCard base payer .deck bottom
  let (withItem, itemId) ← placeCard withBottom payer .deck item
  let (withPlain, plainId) ← placeCard withItem payer .deck plain
  let (opposingDeck, _) ← placeCard withPlain opponent .deck payment
  let (opposingBoost, _, _) := applyBoost opposingDeck opponent false
  let prepared ← if boosted then
    (List.replicate 2 payment).foldlM
      (fun state card => (placeCard state payer .deck card).map (fun (added, _) =>
        (applyBoost added payer false).1)) opposingBoost
    else some opposingBoost
  let closed := (closeCombatChainStep prepared).1
  let (ready, workshopId) ← placeInHand closed payer workshop
  let announced ← runActions ready [⟨.player payer, .playCard workshopId⟩, ⟨.player payer, .pass⟩]
  let (choosing, firstEvents) ← (step 64 announced ⟨.player opponent, .pass⟩).toOption
  let opt (putOnTop : Bool) (id : ObjId) : Action := ⟨.player payer, .optPick putOnTop (some id)⟩
  let (resolved, lastEvents) ← if boosted then do
    let bottomed ← runActions choosing [⟨.player payer, .optPick false⟩]
    (step 64 bottomed ⟨.player payer, .optPick true⟩).toOption
    else some (choosing, [])
  let installed := boosted && cost <= 2
  let permanents := resolved.zone (.player payer .permanent)
  let revealed := if boosted then Event.revealed payer itemId item.id else .revealed payer plainId plain.id
  return closed.boostsOnChain.isEmpty && closed.boostsThisTurn.count payer == (if boosted then 2 else 0) &&
    (legalActions choosing).contains (opt true itemId) == boosted &&
    !(legalActions choosing).contains (opt true bottomId) &&
    (firstEvents ++ lastEvents).contains revealed &&
    permanents.length == (if installed then 1 else 0) &&
    resolved.pendingTriggers.map (·.source) == permanents &&
    permanents.all (fun id => (resolved.cardDefOf? id).any (·.id == item.id) && steam resolved id == 1) &&
    (resolved.zone (.player payer .deck)).head? ==
      some (if installed then bottomId else if boosted then itemId else plainId)

#guard optItemScenario FabCards.CRU.CRU_115_R 2 true == some true
#guard optItemScenario FabCards.CRU.CRU_116_Y 2 true == some true
#guard optItemScenario FabCards.CRU.CRU_117_B 0 true == some true
#guard optItemScenario FabCards.CRU.CRU_115_R 3 true == some true
#guard optItemScenario FabCards.CRU.CRU_115_R 2 false == some true

end FabTest.CruMechanologistSimulations
