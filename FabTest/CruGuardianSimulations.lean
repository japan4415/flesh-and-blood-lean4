module

import FabCards.CRU
meta import FabCards.CRU

import Fab.Invariant.Info
meta import Fab.Invariant.Info

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Crucible of War Guardian rule simulations -/

namespace FabTest.CruGuardianSimulations

open Fab FabTest.CruSimulationFixtures

private def attackWithoutDefense (state : GameState) (card : CardDef) :
    Option (GameState × Nat) := do
  let (ready, id) ← placeInHand state payer card
  let announce : Action := ⟨.player payer, .playCard id⟩
  let defending ← runActions ready (announce :: (passBoth ++ passBoth))
  let finish := ⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth)
  let resolved ← runActions defending finish
  let link ← resolved.combat.bind CombatChain.activeLink?
  return (resolved, link.damageDealt)

-- CRU024 motivates distinguishing a repeatable weapon activation from a once-per-turn one
-- (CR 5.2.2, 8.3.1).
private def repeatWeaponAttack (oncePerTurn : Bool) : Option Bool := do
  let hammer : CardDef :=
    { id := ⟨"simulation-repeat-weapon"⟩
      front := { name := "Test hammer", types := [.weapon], subtypes := [.hammer, .twoHanded]
                 power := some 6
                 abilities := [.activated .action oncePerTurn { actionPoints := 1, resources := 4 }
                   [] none false { body := .prim .weaponAttack }] } }
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[hammer]⟩, turn := 3, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let funded := ((initial.setLife payer 20).setLife opponent 20).setPool payer
    { actionPoints := 2, resources := 8 }
  let (ready, weaponId) ← placeCard funded payer .weapon hammer
  let swing : Action := ⟨.player payer, .attackWeapon weaponId⟩
  let firstHalf := swing :: (passBoth ++ passBoth)
  let finish := ⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth)
  let first ← runActions ready (firstHalf ++ finish)
  let firstLink ← first.combat.bind CombatChain.activeLink?
  let enoughAfterFirst := first.poolOf payer == { actionPoints := 1, resources := 4 }
  let sourcePreserved := firstLink.attackSource == some weaponId
  let firstDamage := first.lifeOf opponent == 14 && firstLink.damageDealt == 6
  if oncePerTurn then
    return firstDamage && sourcePreserved && enoughAfterFirst &&
      !((legalActions first).contains swing) && (runActions first [swing]).isNone
  let second ← runActions first (firstHalf ++ finish)
  let secondLink ← second.combat.bind CombatChain.activeLink?
  return firstDamage && sourcePreserved && enoughAfterFirst &&
    (legalActions first).contains swing && secondLink.attackSource == some weaponId &&
    secondLink.turnAttackOrdinal == 2 && secondLink.damageDealt == 6 &&
    second.lifeOf opponent == 8 && second.turn == ready.turn &&
    second.poolOf payer == { actionPoints := 0, resources := 0 } &&
    !((legalActions second).contains swing)

#guard repeatWeaponAttack false == some true
#guard repeatWeaponAttack true == some true

-- CRU025 motivates combining a paid destruction, a turn-wide keyword filter, and Temper
-- (CR 5.2.2, 6.2, 8.3.5, 8.3.10).
private def crushOnlyBonus : Option Bool := do
  let equipment : CardDef :=
    { id := ⟨"simulation-crush-equipment"⟩
      front := { name := "Test arm equipment", types := [.equipment], subtypes := [.arms]
                 defense := some 2, keywords := [.temper]
                 abilities := [.activated .action false { actionPoints := 1, resources := 3 }
                   [{ cost := .destroySelf }] none true
                   { body := .grant (.allAttacks { keywords := [.crush] })
                       (.addPower (.const 2)) .thisTurn }] } }
  let strike (id : String) (keywords : List KeywordInst) : CardDef :=
    { id := ⟨id⟩
      front := { name := "Test attack", types := [.action], subtypes := [.attack], power := some 5
                 cost := some { actionPoints := 1 }, keywords := keywords } }
  let crush := strike "simulation-crush-attack" [.crush, .goAgain]
  let plain := strike "simulation-non-crush-attack" []
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[equipment, crush, plain]⟩, turn := 3
      active := some payer, phase := .actionPhase, turnOrder := [payer, opponent]
      pending := [.priority payer 0] }
  let funded := ((initial.setLife payer 20).setLife opponent 20).setPool payer
    { actionPoints := 1, resources := 3 }
  let (equipped, equipId) ← placeCard funded payer .arms equipment
  let (onChain, armorId) ← moveObj equipped equipId .combatChain .top false
  let (wornOnce, _) := applyEquipmentWear onChain armorId
  let (defendedAgain, armorAgain) ← moveObj wornOnce armorId .combatChain .top false
  let (wornOut, _) := applyEquipmentWear defendedAgain armorAgain
  let graveyard := Zone.player payer .graveyard
  let destroyed (state : GameState) := (state.zone graveyard).any fun id =>
    (state.cardDefOf? id).any (·.id == equipment.id)
  let paid ← runActions equipped [⟨.player payer, .activateAbility equipId 0 none⟩]
  let buffed ← runActions paid passBoth
  let (first, firstDamage) ← attackWithoutDefense buffed crush
  let (second, secondDamage) ← attackWithoutDefense first crush
  let (_, plainDamage) ← attackWithoutDefense buffed plain
  let (_, expiredDamage) ← attackWithoutDefense (buffed.expireEffects .thisTurn) crush
  return objEffectiveDefense wornOnce armorId == some 1 && destroyed wornOut &&
    destroyed paid && paid.activeEffects.isEmpty &&
    (paid.poolOf payer).resources == 0 && (paid.poolOf payer).actionPoints == 0 &&
    (buffed.poolOf payer).actionPoints == 1 && first.turn == second.turn &&
    [firstDamage, secondDamage, plainDamage, expiredDamage] == [7, 7, 5, 5]

#guard crushOnlyBonus == some true

-- Mangle checks actual damage and requires the defending hero's worn equipment at both target checks.
private def crushEquipmentScenario (blockDefense prevented : Int) : Option Bool := do
  let attacker := FabCards.CRU.CRU_026_R
  let blocker : CardDef :=
    { id := ⟨"simulation-crush-blocker"⟩
      front := { name := "Test defender", types := [.action], defense := some blockDefense } }
  let armor (id : String) (slot : Subtype) : CardDef :=
    { id := ⟨id⟩
      front := { name := "Test equipment", types := [.equipment], subtypes := [slot]
                 defense := some 2 } }
  let worn := armor "simulation-worn-equipment" .head
  let fresh := armor "simulation-fresh-equipment" .chest
  let item : CardDef :=
    { id := ⟨"simulation-marked-item"⟩
      front := { name := "Test item", types := [.action], subtypes := [.item] } }
  let start : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[attacker, blocker, worn, fresh, item]⟩,
      turn := 3, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent]
      pending := [.priority payer 0] }
  let funded := ((start.setLife payer 20).setLife opponent 20).setPool payer
    { actionPoints := 1, resources := 4 }
  let (withAttack, attackId) ← placeInHand funded payer attacker
  let (holding, blockId) ← placeInHand withAttack opponent blocker
  let (equipped, eligible) ← placeCard holding opponent .head worn
  let (secondArmor, clean) ← placeCard equipped opponent .chest fresh
  let (ownArmor, own) ← placeCard secondArmor payer .head worn
  let (withItem, itemId) ← placeCard ownArmor opponent .permanent item
  let board := [eligible, own, itemId].foldl (fun state id =>
    updateSingleObject state id (·.addCounterVal .minusOneDefense 1)) withItem
  let ready := if prevented > 0 then
    (execPrim board payer attackId []
      (.preventNextDamage .opposingHero (.const prevented) .thisTurn)).1
  else board
  let play : Action := ⟨.player payer, .playCard attackId⟩
  let defending ← runActions ready (play :: (passBoth ++ passBoth))
  let actions : List Action := [⟨.player opponent, .defendCard blockId⟩,
    ⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth
  let damaged ← runActions defending actions
  let link ← damaged.combat.bind CombatChain.activeLink?
  let expectedDamage := (8 - blockDefense - prevented).toNat
  let dealt := link.damageDealt == expectedDamage
  if expectedDamage < 4 then
    return dealt && damaged.pendingTriggers.isEmpty
  let [trigger] ← some damaged.pendingTriggers | none
  let choosing ← runActions damaged [⟨.player payer, .pickTriggerStart payer⟩]
  let target (id : ObjId) : Action := ⟨.player payer, .pickTrigger trigger.id none (some id)⟩
  let (stacked, events) ← (step 64 choosing (target eligible)).toOption
  let layer ← (stacked.zone .stack).head?
  let destroyed ← runActions stacked passBoth
  let counterless := updateSingleObject stacked eligible (·.clearCounterVal .minusOneDefense)
  let escaped ← runActions counterless passBoth
  let withNoTarget := updateSingleObject defending eligible (·.clearCounterVal .minusOneDefense)
  let noTarget ← runActions withNoTarget actions
  let graveyard := Zone.player opponent .graveyard
  return dealt && legalFrameActions choosing == [target eligible] &&
    (runActions choosing [target clean]).isNone && (runActions choosing [target own]).isNone &&
    (runActions choosing [target itemId]).isNone && events == [.targetedEquipment layer eligible] &&
    ((destroyed.zone graveyard).any fun id => (destroyed.cardDefOf? id).any (·.id == worn.id)) &&
    destroyed.locate eligible == none && destroyed.locate clean == some (.player opponent .chest) &&
    destroyed.locate own == some (.player payer .head) &&
    escaped.locate eligible == some (.player opponent .head) && noTarget.pendingTriggers.isEmpty

#guard crushEquipmentScenario 4 0 == some true
#guard crushEquipmentScenario 5 0 == some true
#guard crushEquipmentScenario 4 1 == some true

-- CRU027 uses actual damage, limits the private look to the prefix, and leaves the tail in place.
private def sameNameDeckScenario (damage : Nat) (emptyDeck : Bool := false) : Option Bool := do
  let attack := FabCards.CRU.CRU_027_Y
  let blocker : CardDef :=
    { id := ⟨"simulation-cleansing-blocker"⟩
      front := { name := "Test blocker", types := [.action], defense := some (10 - Int.ofNat damage) } }
  let entry (id name : String) (pitch : Nat) (color : ColorStrip) : CardDef :=
    { id := ⟨id⟩, front := { name, types := [.action], pitch := some pitch, color := some color } }
  let red := entry "simulation-same-name-first" "Same name" 1 .red
  let blue := entry "simulation-same-name-second" "Same name" 3 .blue
  let other := entry "simulation-different-name" "Different name" 2 .yellow
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[attack, blocker, red, blue, other]⟩, turn := 3
      turnOrder := [payer, opponent], active := some payer, phase := .actionPhase
      pending := [.priority payer 0] }
  let funded := ((initial.setLife payer 20).setLife opponent 20).setPool payer
    { actionPoints := 1, resources := 7 }
  let (ready, deckIds) ← (if emptyDeck then [] else [red, other, other, blue, other, red]).foldlM
    (fun (state, ids) card => do
      let (placed, id) ← placeCard state opponent .deck card
      return (placed, id :: ids)) (funded, [])
  let (holding, blockId) ← placeInHand ready opponent blocker
  let (ready, attackId) ← placeInHand holding payer attack
  let defending ← runActions ready (⟨.player payer, .playCard attackId⟩ :: (passBoth ++ passBoth))
  let damaged ← runActions defending ([⟨.player opponent, .defendCard blockId⟩,
    ⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let link ← damaged.combat.bind CombatChain.activeLink?
  if link.damageDealt != damage then return false
  if damage < 4 then return damaged.pendingTriggers.isEmpty
  let [trigger] ← some damaged.pendingTriggers | none
  let looking ← runActions damaged ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let deck := Zone.player opponent .deck
  let banished := Zone.player opponent .banished
  if emptyDeck then
    return (view payer looking).selectionChoices.isEmpty && (looking.zone banished).isEmpty &&
      ((looking.zone .stack).isEmpty && !(legalFrameActions looking).any fun action =>
        match action.kind with | .pickShuffleCard _ => true | _ => false)
  let [first, second, third, fourth, fifth, bottom] ← some deckIds | none
  let pick (id : ObjId) : Action := ⟨.player payer, .pickShuffleCard (some id)⟩
  let confirm : Action := ⟨.player payer, .pickShuffleCard none⟩
  let chosen ← runActions looking [pick first]
  let ordering ← runActions chosen [pick third, confirm]
  let finished ← runActions ordering [pick fifth, pick second, pick fourth, confirm]
  let oneOnly ← runActions looking [pick third, confirm, pick fifth, pick second, pick first, pick fourth, confirm]
  let ids := (finished.zone banished).filterMap (fun id => (finished.cardDefOf? id).map (·.id))
  let otherPending := (view opponent looking).pending.head?
  let masked := match otherPending with
    | some (.chooseShuffleCards _ _ candidates selected _ search) =>
      candidates.isEmpty && selected.isEmpty && search.all fun plan =>
        plan.viewedCards.isNone && plan.sameNameDeck.isNone
    | _ => false
  return (view payer looking).selectionChoices.map Prod.fst == [first, second, third, fourth, fifth] &&
    (view opponent looking).selectionChoices.isEmpty && masked &&
    (runActions looking [confirm]).isNone && (runActions looking [pick bottom]).isNone &&
    (runActions looking [⟨.player opponent, .pickShuffleCard (some first)⟩]).isNone &&
    (runActions chosen [pick second]).isNone && (runActions chosen [pick first]).isNone &&
    (runActions ordering [confirm]).isNone && (runActions ordering [pick bottom]).isNone &&
    (view payer ordering).selectionChoices.map Prod.fst == [second, fourth, fifth] &&
    (view opponent ordering).selectionChoices.isEmpty && ids.isPerm [red.id, blue.id] &&
    (finished.zone banished).all (fun id => (finished.obj? id).any (fun obj => !obj.faceDown)) &&
    finished.zone deck == [fifth, second, fourth, bottom] &&
    oneOnly.zone deck == [fifth, second, first, fourth, bottom] &&
    decide (finished.physIds.Perm ready.physIds)

#guard sameNameDeckScenario 3 == some true
#guard sameNameDeckScenario 4 == some true
#guard sameNameDeckScenario 4 true == some true

private def startActionPhase (state : GameState) (turnPlayer : PlayerId) : Option GameState :=
  let ready := { state with
    active := some turnPlayer, phase := .startPhase, pending := [.actionPhaseStart turnPlayer] }
  ((advance 64 ready []).toOption).map Prod.fst

private def resolveSingleTrigger (state : GameState) (controller : PlayerId) : Option GameState := do
  let trigger ← state.pendingTriggers.head?
  if state.pendingTriggers.length != 1 || trigger.controller != controller then none else
    let other := if controller == payer then opponent else payer
    runActions state [⟨.player controller, .pickTriggerStart controller⟩,
      ⟨.player controller, .pickTrigger trigger.id⟩, ⟨.player controller, .pass⟩,
      ⟨.player other, .pass⟩]

private def simulatedHitSources (state : GameState) (attack : ObjId) (damage : Nat) : Option (List ObjId) := do
  let result := finishCombatDamage { state with pendingTriggers := [] } attack damage []
  let link ← result.combat.bind CombatChain.activeLink?
  if link.damageDealt != damage || link.hit != decide (0 < damage) then none
  else some (result.pendingTriggers.map (·.source))

private def hitTriggerSourceScenario (state : GameState)
    (strike watcher : CardDef) : Option (List ObjId × ObjId × List ObjId) := do
  let (withWatcher, observer) ← placeCard state opponent .permanent watcher
  let (ready, id) ← addObject withWatcher .combatChain
    { kind := .card ⟨withWatcher.nextId⟩ strike.id, owner := opponent, controller := opponent
      timestamp := ⟨0⟩ } .top
  let oldSource : ObjId := ⟨ready.nextId + 1⟩
  let lki := captureLki ready id opponent
  let link : ChainLink :=
    { linkId := ⟨1⟩, attacker := opponent, defender := payer, attack := some id
      attackLki := lki
      grantedAbilities := [.triggered .onHitHero false none none { body := .nop }] }
  let delayed : DelayedTrigger :=
    { id := ready.nextTimestamp, controller := opponent, source := oldSource, sourceLki := some lki
      watch := .nextAttackActionHitThisTurn ready.turn }
  let board := { ready with
    combat := some { step := .reaction, links := [link] }
    delayedTriggers := [delayed], nextTimestamp := ready.nextTimestamp + 1 }
  let sources ← simulatedHitSources board id 4
  let sourcesOnMiss ← simulatedHitSources board id 0
  if !sourcesOnMiss.isEmpty then none
  else return (sources, observer, [id, id, id, observer, oldSource])

private def hitSuppressingAuraScenario (qualified : Bool) : Option Bool := do
  let aura := FabCards.CRU.CRU_028_B
  let pitched (name : String) (cost : Nat) : CardDef :=
    { id := ⟨name⟩, front := { name, types := [.action], cost := some { resources := cost } } }
  let high := pitched "simulation-high-cost-pitch" 3
  let low := pitched "simulation-low-cost-pitch" 2
  let hero : CardDef :=
    { id := ⟨"simulation-intellect-hero"⟩
      front := { name := "Test hero", types := [.hero], intellect := some 4, life := some 20 } }
  let strike : CardDef :=
    { id := ⟨"simulation-hit-source"⟩
      front := { name := "Test attack", types := [.action], subtypes := [.attack], power := some 4
                 abilities := [.triggered .onHit false none none { body := .nop },
                   .triggered .onCrush false none none { body := .nop }] } }
  let watcher : CardDef :=
    { id := ⟨"simulation-external-hit-source"⟩
      front := { name := "Test hit watcher", types := [.action], subtypes := [.item]
                 abilities := [.triggered .onAttackActionHit false none none
                   { body := .nop }] } }
  let start : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[aura, high, low, hero, strike, watcher]⟩, turn := 3
      active := some payer, turnOrder := [payer, opponent], phase := .actionPhase
      pending := [.priority payer 0] }
  let funded := ((start.setLife payer 20).setLife opponent 20).setPool payer
    { actionPoints := 1, resources := 3 }
  let (withHero, heroId) ← placeCard funded payer .hero hero
  let (withPitch, _) ← placeCard withHero payer .pitch high
  let (prepared, _) ← placeCard withPitch payer .pitch (if qualified then high else low)
  let (ready, cardId) ← placeInHand prepared payer aura
  let entering ← runActions ready (⟨.player payer, .playCard cardId⟩ :: passBoth)
  let emerged ← resolveSingleTrigger entering payer
  let intellect (board : GameState) := (board.characteristics heroId).bind (·.intellect)
  let outsideTurn := emerged.expireEffects .thisTurn
  let otherPhase ← startActionPhase { outsideTurn with turn := 4 } opponent
  let (suppressed, observer, _) ← hitTriggerSourceScenario otherPhase strike watcher
  let auraId ← (otherPhase.zone (.player payer .permanent)).head?
  let muted := updateSingleObject otherPhase auraId (fun object => { object with faceDown := true })
  let (mutedSources, _, allSources) ← hitTriggerSourceScenario muted strike watcher
  let ownPhase ← startActionPhase { otherPhase with turn := 5 } payer
  let destroyed ← resolveSingleTrigger ownPhase payer
  let (restored, _, expected) ← hitTriggerSourceScenario destroyed strike watcher
  return intellect emerged == some (if qualified then 5 else 4) &&
    intellect outsideTurn == some 4 && otherPhase.pendingTriggers.isEmpty &&
    suppressed == [observer] && mutedSources.isPerm allSources && restored.isPerm expected &&
    (destroyed.zone (.player payer .permanent)).isEmpty &&
    (destroyed.zone (.player payer .graveyard)).any fun id =>
      (destroyed.cardDefOf? id).any (·.id == aura.id)

#guard hitSuppressingAuraScenario true == some true
#guard hitSuppressingAuraScenario false == some true

-- CRU029–CRU031 and CRU038–CRU040 motivate expiration and consumption of
-- class-filtered modifiers on the next attack action (CR 4.3, 6.2, 7.7, 8.3.4).
private def nextGuardianAttackScenario (aura : CardDef) (bonus : Int) (dominated : Bool) :
    Option Bool := do
  let guardian : List Supertype := [.class_ .guardian]
  let cost := (aura.front.cost.getD {}).resources
  let attack (name : String) (classes : List Supertype) : CardDef :=
    { id := ⟨name⟩
      front := { name, types := [.action], subtypes := [.attack], supertypes := classes
                 power := some 4, cost := some { actionPoints := 1 }, keywords := [.goAgain] } }
  let classAttack := attack "Test class attack" guardian
  let genericAttack := attack "Test generic attack" []
  let classAction : CardDef :=
    { id := ⟨"simulation-guardian-setup"⟩
      front := { name := "Test class setup", types := [.action], supertypes := guardian
                 cost := some { actionPoints := 1 }, keywords := [.goAgain] } }
  let blocker : CardDef :=
    { id := ⟨"simulation-aura-blocker"⟩
      front := { name := "Test blocking card", types := [.action], defense := some 2 } }
  let equipment : CardDef :=
    { id := ⟨"simulation-aura-armor"⟩
      front := { name := "Test armor", types := [.equipment], subtypes := [.head]
                 defense := some 1 } }
  let initial : GameState :=
    { config := GameConfig.ccDuel
      cards := ⟨[aura, classAttack, genericAttack, classAction, blocker, equipment]⟩
      turn := 3, active := some payer, turnOrder := [payer, opponent], phase := .actionPhase
      pending := [.priority payer 0] }
  let funded := ((initial.setLife payer 40).setLife opponent 40).setPool payer
    { actionPoints := 1, resources := cost }
  let (ready, auraInHand) ← placeInHand funded payer aura
  let installed ← runActions ready (⟨.player payer, .playCard auraInHand⟩ :: passBoth)
  let otherPhase ← startActionPhase { installed with turn := 4 } opponent
  let ownPhase ← startActionPhase { otherPhase with turn := 5 } payer
  let buffed ← resolveSingleTrigger ownPhase payer
  let (holding, setupId) ← placeInHand buffed payer classAction
  let setup ← runActions holding (⟨.player payer, .playCard setupId⟩ :: passBoth)
  let (afterGeneric, genericDamage) ← attackWithoutDefense setup genericAttack
  let (afterFirst, firstDamage) ← attackWithoutDefense afterGeneric classAttack
  let (afterSecond, secondDamage) ← attackWithoutDefense afterFirst classAttack
  let (_, expiredDamage) ← attackWithoutDefense (buffed.expireEffects .thisTurn) classAttack
  let (withAttack, attackId) ← placeInHand afterGeneric payer classAttack
  let (withBlocker, blockFirst) ← placeInHand withAttack opponent blocker
  let (withBlockers, blockSecond) ← placeInHand withBlocker opponent blocker
  let (equipped, armor) ← placeCard withBlockers opponent .head equipment
  let defending ← runActions equipped (⟨.player payer, .playCard attackId⟩ :: passBoth ++ passBoth)
  let blocked ← runActions defending [⟨.player opponent, .defendCard blockFirst⟩]
  let firstLink ← blocked.combat.bind CombatChain.activeLink?
  let secondLink ← afterSecond.combat.bind CombatChain.activeLink?
  let options := legalActions blocked
  let effectCount := if dominated then 2 else 1
  return otherPhase.pendingTriggers.isEmpty &&
    (otherPhase.zone (.player payer .permanent)).length == 1 &&
    (buffed.zone (.player payer .permanent)).isEmpty &&
    (buffed.zone (.player payer .graveyard)).any (fun id =>
      (buffed.cardDefOf? id).any (·.id == aura.id)) &&
    buffed.activeEffects.length == effectCount && afterGeneric.activeEffects.length == effectCount &&
    afterFirst.activeEffects.isEmpty && afterSecond.turn == buffed.turn &&
    linkHasKeyword blocked firstLink .dominate == dominated &&
    !linkHasKeyword afterSecond secondLink .dominate &&
    options.contains ⟨.player opponent, .defendCard blockSecond⟩ == !dominated &&
    options.contains ⟨.player opponent, .defendCard armor⟩ &&
    [genericDamage, firstDamage, secondDamage, expiredDamage] == [4, (4 + bonus).toNat, 4, 4]

#guard nextGuardianAttackScenario FabCards.CRU.CRU_029_R 10 false == some true
#guard nextGuardianAttackScenario FabCards.CRU.CRU_030_Y 9 false == some true
#guard nextGuardianAttackScenario FabCards.CRU.CRU_031_B 8 false == some true
#guard nextGuardianAttackScenario FabCards.CRU.CRU_038_R 3 true == some true
#guard nextGuardianAttackScenario FabCards.CRU.CRU_039_Y 2 true == some true
#guard nextGuardianAttackScenario FabCards.CRU.CRU_040_B 1 true == some true

-- CRU032–CRU037 motivate a restriction scoped to the damaged hero's next action phase
-- (CR 4.3, 6.3.2, 7.5, 8.3.7).
private def crushPhaseScenario (crushAttack : CardDef) (playRestriction : Bool)
    (printedPower prevention : Nat) :
    Option Bool := do
  let candidate (name : String) (power : Int) (subtypes : List Subtype) : CardDef :=
    { id := ⟨name⟩
      front := { name, types := [.action], subtypes, power := some power
                 cost := some { actionPoints := 1 } } }
  let low := candidate "Test power three" 3 [.attack]
  let high := candidate "Test power four" 4 [.attack]
  let nonAttack := candidate "Test nonattack" 3 []
  let weapon : CardDef :=
    { id := ⟨"simulation-phase-weapon"⟩
      front := { name := "Test weapon", types := [.weapon], power := some 3
                 abilities := [.activated .action false { actionPoints := 1 }
                   [] none false { body := .prim .weaponAttack }] } }
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[crushAttack, low, high, nonAttack, weapon]⟩
      turn := 3, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent]
      pending := [.priority payer 0] }
  let funded := ((initial.setLife payer 30).setLife opponent 30).setPool payer
    { actionPoints := 1, resources := 4 }
  let (withLow, lowId) ← placeInHand funded opponent low
  let (withHigh, highId) ← placeInHand withLow opponent high
  let (withNonAttack, nonAttackId) ← placeInHand withHigh opponent nonAttack
  let (withWeapon, weaponId) ← placeCard withNonAttack opponent .weapon weapon
  let (withOther, otherId) ← placeInHand withWeapon payer low
  let shielded := (execPrim withOther payer otherId []
    (.preventNextDamage .opposingHero (.const prevention) .thisTurn)).1
  let (announced, attack) ← placeInHand shielded payer crushAttack
  let defending ← runActions announced (⟨.player payer, .playCard attack⟩ :: passBoth ++ passBoth)
  let damaged ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let link ← damaged.combat.bind CombatChain.activeLink?
  let active := 4 <= printedPower - prevention
  let settled ← if active then resolveSingleTrigger damaged payer else some damaged
  let (effectBoard, _) := closeCombatChainStep settled
  let unrelatedPhase ← startActionPhase { effectBoard with turn := 4 } payer
  let ready ← startActionPhase { unrelatedPhase with turn := 5 } opponent
  let expired := beginEndPhase ready opponent []
  let nextOwn ← startActionPhase { expired with turn := 7 } opponent
  let checkedWindow := link.damageDealt == printedPower - prevention &&
    effectBoard.activeEffects.any (·.duration == .nextActionPhase) == active &&
    unrelatedPhase.activeEffects.any (·.duration == .nextActionPhase) == active &&
    ready.activeEffects.any (·.duration == .thisActionPhase) == active &&
    nextOwn.activeEffects.all (·.duration != .thisActionPhase)
  let effect (id : Nat) (target : ObjId) (op : EffectOp) : ContinuousEffect :=
    { id, source := target, target := .obj target, op, controller := opponent
      timestamp := ⟨id⟩, duration := .thisTurn }
  let modified := { ready with
    activeEffects := ready.activeEffects ++ [effect 1 lowId (.addPower 4), effect 2 lowId (.subPower 1),
      effect 3 highId (.subPower 2), effect 4 otherId (.addPower 4),
      effect 5 weaponId (.addPower 4), effect 6 nonAttackId (.addPower 4)] }
  let play (id : ObjId) : Action := ⟨.player opponent, .playCard id⟩
  if playRestriction then
    let allowed := legalActions modified
    let changedBase := { modified with
      activeEffects := modified.activeEffects ++ [effect 7 lowId (.setBasePower 4)] }
    return checkedWindow && (allowed.contains (play lowId) == !active) &&
      (runActions modified [play lowId]).isSome == !active &&
      allowed.contains (play highId) && allowed.contains (play nonAttackId) &&
      allowed.contains ⟨.player opponent, .attackWeapon weaponId⟩ &&
      (legalActions changedBase).contains (play lowId) &&
      (legalActions nextOwn).contains (play lowId)
  else
    let changedBase := { modified with
      activeEffects := modified.activeEffects ++ [effect 7 lowId (.setBasePower 5)] }
    let waits := applyChainLinkMod modified opponent weaponId [] (.nextAttack .attackAction)
      (.addPower (.const 3)) .thisTurn
    let attacking ← runActions waits (play lowId :: passBoth.reverse ++ passBoth.reverse)
    let attack ← attacking.combat.bind CombatChain.activeLink?
    let source ← attack.attack
    let buffed := applyChainLinkMod attacking opponent source [] .self_
      (.addPower (.const 2)) .thisChainLink
    let weakened := applyChainLinkMod buffed payer source [] (.obj .currentAttack)
      (.addPower (.const (-1))) .thisChainLink
    let finalLink ← weakened.combat.bind CombatChain.activeLink?
    return checkedWindow &&
      objEffectivePower modified lowId == some (if active then 2 else 6) &&
      objEffectivePower changedBase lowId == some (if active then 4 else 8) &&
      objEffectivePower modified highId == some 2 &&
      objEffectivePower modified weaponId == some 7 &&
      objEffectivePower modified nonAttackId == some 7 &&
      objEffectivePower modified otherId == some 7 &&
      linkAttackPower weakened finalLink == (if active then 2 else 7)

#guard crushPhaseScenario FabCards.CRU.CRU_032_R true 7 3 == some true
#guard crushPhaseScenario FabCards.CRU.CRU_033_Y true 6 2 == some true
#guard crushPhaseScenario FabCards.CRU.CRU_034_B true 5 1 == some true
#guard crushPhaseScenario FabCards.CRU.CRU_032_R true 7 4 == some true
#guard crushPhaseScenario FabCards.CRU.CRU_035_R false 8 4 == some true
#guard crushPhaseScenario FabCards.CRU.CRU_036_Y false 7 3 == some true
#guard crushPhaseScenario FabCards.CRU.CRU_037_B false 6 2 == some true
#guard crushPhaseScenario FabCards.CRU.CRU_035_R false 8 5 == some true

-- CRU041–CRU043 motivate physical-only prevention that is spent on one event,
-- including when the damage is less than the prevention amount (CR 6.4.10, 8.5.3).
private def settlePhysicalPrevention (state : GameState) (target : PlayerId)
    (kind : DamageKind) (damage : Nat) : GameState :=
  let incoming : ReplacementState := { event := .damage target kind damage }
  let candidate := state.activeReplacements.find? (·.eligible .prevention incoming)
  let result := if kind == .physical then
    candidate.elim incoming (applyOneReplacement incoming)
    else incoming
  (settleDamage state target kind result).1

private def nextPhysicalDamageScenario (amount : Nat) : Option Bool := do
  let prevention : CardDef :=
    { id := ⟨"simulation-physical-prevention-instant"⟩
      front := { name := "Test prevention instant", types := [.instant]
                 playEffect := some { body := .prim (.preventDamageOnce .controller
                   (.const amount)) } } }
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[prevention]⟩, turn := 3
      active := some payer, turnOrder := [payer, opponent], phase := .actionPhase
      pending := [.priority payer 0] }
  let living := (initial.setLife payer 40).setLife opponent 40
  let (ready, id) ← placeInHand living payer prevention
  let installed ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let arcane := settlePhysicalPrevention installed payer .arcane 5
  let generic := settlePhysicalPrevention arcane payer .generic 3
  let otherPlayer := settlePhysicalPrevention generic opponent .physical 5
  let zero := settlePhysicalPrevention otherPlayer payer .physical 0
  let first := settlePhysicalPrevention zero payer .physical 1
  let second := settlePhysicalPrevention first payer .physical 9
  let large := settlePhysicalPrevention zero payer .physical 9
  let (expired, _) ← (advance 64 { installed with pending := [.endTurnCleanup payer] } []).toOption
  let nextTurn := settlePhysicalPrevention expired payer .physical 9
  return installed.activeReplacements.map (·.action) == [.fixedPrevent amount] &&
    zero.activeReplacements == installed.activeReplacements &&
    zero.lifeOf payer == 32 && zero.lifeOf opponent == 35 &&
    first.lifeOf payer == 32 && first.activeReplacements.isEmpty &&
    second.lifeOf payer == 23 && large.lifeOf payer == 23 + Int.ofNat amount &&
    expired.activeReplacements.isEmpty && nextTurn.lifeOf payer == 31

#guard nextPhysicalDamageScenario 3 == some true
#guard nextPhysicalDamageScenario 2 == some true
#guard nextPhysicalDamageScenario 1 == some true

end FabTest.CruGuardianSimulations
