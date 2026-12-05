module

import FabCards.CRU
meta import FabCards.CRU

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Crucible of War Ranger rule simulations -/

namespace FabTest.CruRangerSimulations

open Fab FabTest.CruSimulationFixtures

private def rangerBoard (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer
    { actionPoints := 1, resources := 4 }

private def arrows : CardFilter := { subtypes := [.arrow] }

private def bowFixture (abilities : List Ability := []) : CardDef :=
  { id := ⟨"simulation-ranger-bow"⟩
    front := { name := "Test bow", types := [.weapon], subtypes := [.bow, .twoHanded], abilities } }

private def arrowFixture (name : String) (power : Int := 3) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.arrow, .attack], power := some power
               cost := some { actionPoints := 1 } } }

private def beginAttack (state : GameState) (id : ObjId) : Option GameState :=
  runActions state (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))

private def finishAttack (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))

-- CRU121 loads only a selected arrow into an empty arsenal (CR 3.3.2, 5.2, 8.2.6).
private def loadArrowWithoutDrawing : Option Bool := do
  let bow := bowFixture [
    .activated .action true { actionPoints := 1 } [] none true
      { body := .prim (.putHandArsenal .controller arrows false) }]
  let arrow := arrowFixture "Test arrow for the bow"
  let plain : CardDef :=
    { id := ⟨"simulation-ranger-non-arrow"⟩, front := { name := "Test non-arrow", types := [.action] } }
  let (armed, bowId) ← placeCard (rangerBoard [bow, arrow, plain]) payer .weapon bow
  let (withDeck, top) ← placeCard armed payer .deck plain
  let (withPlain, plainId) ← placeInHand withDeck payer plain
  let (ready, arrowId) ← placeInHand withPlain payer arrow
  let activate : Action := ⟨.player payer, .activateAbility bowId 0 none⟩
  let choosing ← runActions ready (activate :: passBoth)
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let loaded ← runActions choosing [pick (some arrowId), pick none]
  let declined ← runActions choosing [pick none]
  let (full, prior) ← placeCard ready payer .arsenal plain
  let unchanged ← runActions full (activate :: passBoth)
  let arsenal := Zone.player payer .arsenal
  let current ← (loaded.zone arsenal).head?
  let attack ← beginAttack loaded current
  return (legalActions choosing).contains (pick (some arrowId)) &&
    !(legalActions choosing).contains (pick (some plainId)) &&
    (loaded.zone (.player payer .deck)) == [top] && loaded.zone (.player payer .hand) == [plainId] &&
    (loaded.obj? current).any (fun obj => !obj.faceDown) &&
    loaded.poolOf payer == ready.poolOf payer && !(legalActions loaded).contains activate &&
    (declined.zone arsenal).isEmpty && (unchanged.zone arsenal) == [prior] &&
    (attack.combat.bind CombatChain.activeLink?).any (·.playedFromArsenal)

#guard loadArrowWithoutDrawing == some true

-- Perch Grapplers checks the arrow's facing at announcement and its turn-long duration.
private def arsenalEquipmentScenario (faceUp fresh : Bool) : Option Bool := do
  let boots := FabCards.CRU.CRU_122
  let bow := bowFixture []
  let arrow := arrowFixture "Test arsenal arrow"
  let (equipped, source) ← placeCard (rangerBoard [boots, bow, arrow]) payer .legs boots
  let (withBow, _) ← placeCard equipped payer .weapon bow
  let (ready, arrowId) ← placeCard withBow payer .arsenal arrow
  let faced := updateSingleObject ready arrowId (fun obj => { obj with faceDown := !faceUp })
  let (onChain, defended) ← moveObj faced source .combatChain .top false
  let broken := (applyEquipmentWear onChain defended).1
  let paid ← runActions faced [⟨.player payer, .activateAbility source 0 none⟩]
  let resolved ← runActions paid passBoth
  let prepared := if fresh then resolved else resolved.expireEffects .thisTurn
  let attacked ← beginAttack prepared arrowId >>= finishAttack
  let link ← attacked.combat.bind CombatChain.activeLink?
  let secondKeepsGoAgain ← if faceUp && fresh then do
    let (reloaded, second) ← placeCard attacked payer .arsenal arrow
    let resolved ← beginAttack reloaded second >>= finishAttack
    let next ← resolved.combat.bind CombatChain.activeLink?
    some (linkHasKeyword resolved next .goAgain && (resolved.poolOf payer).actionPoints == 1)
    else some true
  let destroyed (state : GameState) :=
    (state.zone (.player payer .graveyard)).any (fun id =>
      (state.cardDefOf? id).any (·.id == boots.id))
  return destroyed broken && destroyed paid && (paid.poolOf payer).actionPoints == 0 &&
    (resolved.poolOf payer).actionPoints == 1 && (resolved.poolOf payer).resources == 2 &&
    link.playedFromArsenal && linkHasKeyword attacked link .goAgain == (faceUp && fresh) &&
    (attacked.poolOf payer).actionPoints == (if faceUp && fresh then 1 else 0) && secondKeepsGoAgain

#guard arsenalEquipmentScenario true true == some true
#guard arsenalEquipmentScenario false true == some true
#guard arsenalEquipmentScenario true false == some true

private def advanceForDefensiveReaction (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: passBoth)

private def resolveSingleTrigger (state : GameState) (controller : PlayerId) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  let turnPlayer ← state.active
  if trigger.controller != controller then none else
    runActions state ([⟨.player turnPlayer, .pickTriggerStart controller⟩,
      ⟨.player controller, .pickTrigger trigger.id⟩] ++
      (if turnPlayer == payer then passBoth else passBoth.reverse))

-- Remorseless distinguishes face-up placement from turning a card up and watches repeated paid actions.
private def arsenalArrowPenaltyScenario (entryFaceUp hits expired : Bool) : Option Bool := do
  let bow := bowFixture []
  let arrow := FabCards.CRU.CRU_123_R
  let reaction : CardDef :=
    { id := ⟨"simulation-arsenal-restricted-defense"⟩
      front := { name := "Test defense response", types := [.defenseReaction], defense := some 2 } }
  let regular : CardDef :=
    { id := ⟨"simulation-life-watched-action"⟩
      front := { name := "Test action card", types := [.action], cost := some { actionPoints := 1 }
                 keywords := [.goAgain] } }
  let (armed, _) ← placeCard (rangerBoard [bow, arrow, reaction, regular]) payer .weapon bow
  let (holding, arrowId) ← placeInHand armed payer arrow
  let (withHandDefense, handId) ← placeInHand holding opponent reaction
  let (withArsenalDefense, arsenalId) ← placeCard withHandDefense opponent .arsenal reaction
  let (withAction, first) ← placeInHand withArsenalDefense opponent regular
  let (withSecond, second) ← placeInHand withAction opponent regular
  let (ready, third) ← placeInHand withSecond opponent regular
  let arsenal := Zone.player payer .arsenal
  let (moved, id) ← moveObj ready arrowId arsenal .top (!entryFaceUp)
  let entry := Event.moved arrowId id (.player payer .hand) arsenal
  let triggered := queueRuleEventTriggers moved [entry]
  let turnedUp := updateSingleObject moved id (fun obj => { obj with faceDown := false })
  let revealed := queueRuleEventTriggers turnedUp [.revealed payer id arrow.id]
  let loaded ← if entryFaceUp then do
    let (ordering, _) ← (advance 64 { triggered with pending := [.flushTriggers, .priority payer 0] } []).toOption
    resolveSingleTrigger ordering payer
    else some revealed
  let prepared := if expired then loaded.expireEffects .thisTurn else loaded
  let defending ← beginAttack prepared id
  let reacting ← advanceForDefensiveReaction defending
  let shielded := if hits then defending else
    (execPrim defending opponent id [] (.preventDamageOnce .controller (.const 5))).1
  let damaged ← runActions shielded (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let link ← damaged.combat.bind CombatChain.activeLink?
  let resolved ← if hits then resolveSingleTrigger damaged payer else some damaged
  let closed := (closeCombatChainStep resolved).1
  let nextTurn := { closed with
    active := some opponent, turn := closed.turn + 1, pending := [.priority opponent 0] }
  let nextTurn := nextTurn.setPool opponent { actionPoints := 1 }
  let play (state : GameState) (object : ObjId) : Option GameState := do
    let announced ← runActions state [⟨.player opponent, .playCard object⟩]
    let settled ← if announced.pendingTriggers.isEmpty then some announced
      else resolveSingleTrigger announced payer
    runActions settled passBoth.reverse
  let once ← play nextTurn first
  let twice ← play once second
  let (cleaned, _) ← (advance 64 { twice with pending := [.endTurnCleanup opponent] } []).toOption
  let later := { cleaned with active := some opponent, phase := .actionPhase, pending := [.priority opponent 0] }
  let final ← play (later.setPool opponent { actionPoints := 1 }) third
  let tax := if hits then 1 else 0
  return triggered.pendingTriggers.map (·.source) == (if entryFaceUp then [id] else []) &&
    revealed.pendingTriggers.isEmpty && canPlayCard reacting opponent handId &&
    canPlayCard reacting opponent arsenalId == (!entryFaceUp || expired) &&
    link.hit == hits && closed.delayedTriggers.length == tax &&
    once.lifeOf opponent == closed.lifeOf opponent - tax &&
    twice.lifeOf opponent == closed.lifeOf opponent - 2 * tax && cleaned.delayedTriggers.isEmpty &&
    final.lifeOf opponent == twice.lifeOf opponent

#guard arsenalArrowPenaltyScenario true true false == some true
#guard arsenalArrowPenaltyScenario false true false == some true
#guard arsenalArrowPenaltyScenario true false false == some true
#guard arsenalArrowPenaltyScenario true true true == some true

-- Poison the Tips reloads independently and only controlled arrows acquire the hit ability.
private def arrowDiscardScenario (hits expired : Bool) : Option Bool := do
  let setup := FabCards.CRU.CRU_124_Y
  let bow := bowFixture []
  let arrow := arrowFixture "Test arrow that forces a discard"
  let ordinary : CardDef :=
    { id := ⟨"simulation-non-arrow-strike"⟩
      front := { name := "Test ordinary attack", types := [.action], subtypes := [.attack]
                 cost := some { actionPoints := 1 }, power := some 3 } }
  let ready := rangerBoard [setup, bow, arrow, ordinary]
  let (withBow, _) ← placeCard ready payer .weapon bow
  let (withSetup, setupId) ← placeInHand withBow payer setup
  let (withArrow, arrowId) ← placeInHand withSetup payer arrow
  let (withPlain, plainId) ← placeInHand withArrow payer ordinary
  let (withFirst, first) ← placeInHand withPlain opponent ordinary
  let (prepared, second) ← placeInHand withFirst opponent ordinary
  let reloading ← runActions prepared (⟨.player payer, .playCard setupId⟩ :: passBoth)
  let decline ← runActions reloading [⟨.player payer, .arsenalSkip⟩]
  let loaded ← runActions reloading [⟨.player payer, .arsenalPut arrowId⟩]
  let arsenal := Zone.player payer .arsenal
  let loadedArrow ← (loaded.zone arsenal).head?
  let plain ← beginAttack decline plainId
  let plainDamaged ← runActions plain (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let current := if expired then loaded.expireEffects .thisTurn else loaded
  let defending ← beginAttack current loadedArrow
  let shielded := if hits then defending else
    (execPrim defending opponent loadedArrow [] (.preventDamageOnce .controller (.const 3))).1
  let damaged ← runActions shielded (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let checked := (loaded.obj? loadedArrow).any (·.faceDown) && (decline.zone arsenal).isEmpty &&
    (loaded.poolOf payer).actionPoints == 1 && plainDamaged.pendingTriggers.isEmpty
  if !hits || expired then return checked && damaged.pendingTriggers.isEmpty
  else
    let selecting ← resolveSingleTrigger damaged payer
    let choice : Action := ⟨.player opponent, .pickDiscardCard second⟩
    let resolved ← runActions selecting [choice]
    return checked && (legalActions selecting).contains choice &&
      !(legalActions selecting).contains ⟨.player payer, .pickDiscardCard second⟩ &&
      resolved.zone (.player opponent .hand) == [first] &&
      (resolved.zone (.player opponent .graveyard)).length == 1

#guard arrowDiscardScenario true false == some true
#guard arrowDiscardScenario false false == some true
#guard arrowDiscardScenario true true == some true

-- Feign Death needs actual damage and spends its fixed prevention on one whole event.
private def fullDamagePreventionScenario (prior next : DamageKind) : Option Bool := do
  let instant := FabCards.CRU.CRU_125_Y
  let (initial, id) ← placeInHand (rangerBoard [instant]) payer instant
  let (damaged, _) := applyDamageWithPrevention initial payer prior 2
  let lost := (execPrim initial payer id [] (.loseLife .controller (.const 2))).1
  let played ← runActions damaged (⟨.player payer, .playCard id⟩ :: passBoth)
  let (opponentDamaged, _) := applyDamageWithPrevention played opponent next 2
  let (zero, _) := applyDamageWithPrevention opponentDamaged payer next 0
  let (prevented, _) := applyDamageWithPrevention zero payer next 190
  let (later, _) := applyDamageWithPrevention prevented payer next 2
  let expired ← (advance 64 { played with pending := [.endTurnCleanup payer] } []).toOption
  let (afterTurn, _) := applyDamageWithPrevention expired.1 payer next 2
  let (unpreventable, _) := applyDamageWithPrevention played payer next 2 (preventable := false)
  return !canPlayCard initial payer id && !canPlayCard lost payer id && canPlayCard damaged payer id &&
    (played.poolOf payer).resources == 3 && zero.activeReplacements.length == 1 &&
    prevented.activeReplacements.isEmpty && prevented.lifeOf payer == 28 &&
    prevented.lifeOf opponent == 28 && later.lifeOf payer == 26 && afterTurn.lifeOf payer == 26 &&
    unpreventable.lifeOf payer == 26 && unpreventable.activeReplacements.isEmpty

#guard fullDamagePreventionScenario .physical .arcane == some true
#guard fullDamagePreventionScenario .arcane .generic == some true
#guard fullDamagePreventionScenario .generic .physical == some true

-- A trap only defends from arsenal. Its payment is made by the attacking hero.
private def trapScenario (trap : CardDef) (pay prevent : Bool) : Option Bool := do
  let armor := (trap.front.defense.getD 0).toNat
  let tripwire := trap.id == FabCards.CRU.CRU_126_R.id
  let pitfall := trap.id == FabCards.CRU.CRU_127_Y.id
  let rockslide := trap.id == FabCards.CRU.CRU_128_B.id
  let buff : Effect := .prim (.gainLife .controller (.const 1))
  let strike : CardDef :=
    { id := ⟨"simulation-trapped-attack"⟩
      front := { name := "Test attack", types := [.action], subtypes := [.attack], power := some 6
                 cost := some { actionPoints := 1 }
                 abilities := [.triggered .onHit false none none { body := buff }] } }
  let watcher : CardDef :=
    { id := ⟨"simulation-damage-not-hit-trigger"⟩
      front := { name := "Test damage watcher", types := [.action], subtypes := [.item]
                 abilities := [.triggered .onControllerDamaged false none none { body := buff }] } }
  let limited : CardDef :=
    { id := ⟨"simulation-once-per-turn-hit"⟩
      front := { name := "Test limited hit trigger", types := [.hero]
                 abilities := [.triggered .onAttackActionHit true none none { body := buff }] } }
  let initial := rangerBoard [trap, strike, watcher, limited]
  let (withHero, heroId) ← placeCard initial payer .hero limited
  let (withWatcher, watcherId) ← placeCard withHero opponent .permanent watcher
  let (withAttack, id) ← placeInHand withWatcher payer strike
  let (withHand, handId) ← placeInHand withAttack opponent trap
  let (ready, arsenalId) ← placeCard withHand opponent .arsenal trap
  let defending ← beginAttack ready id
  let reacting ← advanceForDefensiveReaction defending
  let placed ← runActions reacting ([⟨.player payer, .pass⟩,
    ⟨.player opponent, .playCard arsenalId⟩] ++ passBoth.reverse)
  let link ← placed.combat.bind CombatChain.activeLink?
  let [trigger] ← some placed.pendingTriggers | none
  let guard := if prevent then
    (execPrim placed payer id [] (.preventDamageOnce .controller (.const 2))).1
    else placed
  let choosing ← resolveSingleTrigger guard opponent
  let answer : Action := ⟨.player payer, .pickMay pay⟩
  let noFunds := choosing.setPool payer {}
  let prepared ← runActions choosing [answer]
  let damaged ← runActions prepared passBoth
  let final ← damaged.combat.bind CombatChain.activeLink?
  let expectedPower := if rockslide && !pay then 4 else 6
  let life := if pitfall && !pay && !prevent then 28 else 30
  let suppressed := tripwire && !pay
  return !canPlayCard reacting opponent handId && canPlayCard reacting opponent arsenalId &&
    linkTotalDefense placed link == armor && trigger.attackTarget.isSome == rockslide &&
    !(legalActions noFunds).contains ⟨.player payer, .pickMay true⟩ &&
    !(legalActions choosing).contains ⟨.player opponent, .pickMay pay⟩ &&
    (prepared.poolOf payer).resources == (if pay then 3 else 4) &&
    damaged.lifeOf payer == life && final.damageDealt == expectedPower - armor && final.hit &&
    damaged.lifeOf opponent == 30 - Int.ofNat final.damageDealt &&
    damaged.pendingTriggers.length == (if suppressed then 1 else 3) &&
    damaged.pendingTriggers.any (·.source == watcherId) &&
    damaged.triggeredThisTurn.contains (heroId, 0)

#guard trapScenario FabCards.CRU.CRU_126_R true false == some true
#guard trapScenario FabCards.CRU.CRU_126_R false false == some true
#guard trapScenario FabCards.CRU.CRU_127_Y true false == some true
#guard trapScenario FabCards.CRU.CRU_127_Y false false == some true
#guard trapScenario FabCards.CRU.CRU_127_Y false true == some true
#guard trapScenario FabCards.CRU.CRU_128_B true false == some true
#guard trapScenario FabCards.CRU.CRU_128_B false false == some true

private def passHitWindow (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def resolveArrowHit (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

-- CRU129–CRU131 can refill an empty arsenal after a hit and let the player
-- decline or choose any hand card to load face down (CR 3.3, 7.5).
private def reloadOnHitScenario (power : Int) (hit occupied accept : Bool) : Option Bool := do
  let base := arrowFixture "Test reload-on-hit arrow" power
  let arrow := { base with front := { base.front with
    abilities := [.triggered .onHit false none (some (.zoneEmpty .controller .arsenal))
      { body := .prim (.reload .controller) }] } }
  let bow := bowFixture []
  let action : CardDef :=
    { id := ⟨"simulation-reload-non-arrow"⟩, front := { name := "Test hand card", types := [.action] } }
  let (armed, _) ← placeCard (rangerBoard [arrow, bow, action]) payer .weapon bow
  let (loaded, attackId) ← placeCard armed payer .arsenal arrow
  let (ready, id) ← placeInHand loaded payer action
  let defending ← beginAttack ready attackId
  let arsenal := Zone.player payer .arsenal
  let withArsenal ← if occupied then (placeCard defending payer .arsenal action).map Prod.fst
    else some defending
  let shielded := if hit then withArsenal else
    (execPrim withArsenal opponent attackId []
      (.preventDamageOnce .controller (.const power))).1
  let damaged ← passHitWindow shielded
  let link ← damaged.combat.bind CombatChain.activeLink?
  let checked := link.damageDealt == (if hit then power.toNat else 0)
  if !hit || occupied then
    return checked && damaged.pendingTriggers.isEmpty && damaged.zone arsenal == withArsenal.zone arsenal
  else
    let choosing ← resolveArrowHit damaged
    let action : ActionKind := if accept then .arsenalPut id else .arsenalSkip
    let resolved ← runActions choosing [⟨.player payer, action⟩]
    return checked && (resolved.zone arsenal).length == (if accept then 1 else 0) &&
      (resolved.zone arsenal).all (fun id => (resolved.obj? id).any (·.faceDown)) &&
      (resolved.zone (.player payer .hand)) == (if accept then [] else [id])

#guard reloadOnHitScenario 4 true false true == some true
#guard reloadOnHitScenario 3 true false false == some true
#guard reloadOnHitScenario 2 true false true == some true
#guard reloadOnHitScenario 4 false false true == some true
#guard reloadOnHitScenario 4 true true true == some true

-- CRU132–CRU134 remove abilities through the end of the damaged hero's
-- next turn, including the preceding turns (CR 4.4, 6.2, 7.5).
private def heroAbilityLossScenario (power : Int) (hit : Bool) : Option Bool := do
  let base := arrowFixture "Test hero ability suppressor" power
  let arrow := { base with front := { base.front with
    cost := some { actionPoints := 1, resources := 1 }
    abilities := [.triggered .onHitHero false none none
      { body := .grant (.hero .defendingHero) .loseAllAbilities .untilEndOfNextTurn }] } }
  let hero : CardDef :=
    { id := ⟨"simulation-hero-with-ability"⟩
      front := { name := "Test hero", types := [.hero], life := some 30, intellect := some 4
                 abilities := [.activated .instant false {} [] none false { body := .nop }] } }
  let bow := bowFixture []
  let start := rangerBoard [arrow, bow, hero]
  let (armed, _) ← placeCard start payer .weapon bow
  let (withOwnHero, ownHero) ← placeCard armed payer .hero hero
  let (withHero, heroId) ← placeCard withOwnHero opponent .hero hero
  let (ready, id) ← placeCard withHero payer .arsenal arrow
  let defending ← beginAttack ready id
  let shielded := if hit then defending else
    (execPrim defending opponent id [] (.preventDamageOnce .controller (.const power))).1
  let damaged ← passHitWindow shielded
  let affected ← if hit then resolveArrowHit damaged else some damaged
  let afterAttacker := affected.finishTurnEffects
  let next := { afterAttacker with active := some opponent, turn := 4 }
  let defenderTurn := next.startTurnEffects
  let beforeEnd := { defenderTurn with phase := .endPhase }
  let afterEnd := beforeEnd.finishTurnEffects
  let canActivate (state : GameState) (p : PlayerId) (object : ObjId) :=
    (activationPlan? state p object 0 none).isSome
  return ((affected.characteristics heroId).any (·.abilitiesLost)) == hit &&
    (damaged.pendingTriggers.length == (if hit then 1 else 0)) &&
    (damaged.poolOf payer).resources == 3 && canActivate affected payer ownHero &&
    canActivate afterAttacker opponent heroId == !hit &&
    canActivate defenderTurn opponent heroId == !hit &&
    canActivate beforeEnd opponent heroId == !hit && canActivate afterEnd opponent heroId

#guard heroAbilityLossScenario 5 true == some true
#guard heroAbilityLossScenario 4 true == some true
#guard heroAbilityLossScenario 3 true == some true
#guard heroAbilityLossScenario 5 false == some true

-- CRU135–CRU137 consume a single arrow-only power grant and prevent defense
-- reactions from the hand during that arrow's link (CR 6.2, 7.4, 8.2.6).
private def nextArrowRestrictionScenario (bonus : Int) : Option Bool := do
  let power := Effect.grant (.nextCardPlayed arrows) (.addPower (.const bonus)) .thisTurn
  let setup : CardDef :=
    { id := ⟨"simulation-next-arrow-bonus-setup"⟩
      front := { name := "Test next arrow buff", types := [.action], keywords := [.goAgain]
                 cost := some { actionPoints := 1, resources := 1 }, playEffect := some { body := power } } }
  let strike := arrowFixture "Test restricted arrow"
  let arrow := { strike with front := { strike.front with keywords := [.goAgain] } }
  let nonArrow : CardDef :=
    { id := ⟨"simulation-arrow-bonus-bypass"⟩
      front := { name := "Test normal action attack", types := [.action], subtypes := [.attack]
                 power := some 3, cost := some { actionPoints := 1 }, keywords := [.goAgain] } }
  let defenseReaction : CardDef :=
    { id := ⟨"simulation-arrow-defense-response"⟩
      front := { name := "Test defense reaction", types := [.defenseReaction], defense := some 2 } }
  let bow := bowFixture []
  let (armed, _) ← placeCard (rangerBoard [setup, arrow, nonArrow, defenseReaction, bow])
    payer .weapon bow
  let (withSetup, setupId) ← placeInHand armed payer setup
  let (withOrdinary, plainId) ← placeInHand withSetup payer nonArrow
  let (loaded, arrowId) ← placeCard withOrdinary payer .arsenal arrow
  let (withDefense, handId) ← placeInHand loaded opponent defenseReaction
  let (ready, arsenalId) ← placeCard withDefense opponent .arsenal defenseReaction
  let buffed ← runActions ready (⟨.player payer, .playCard setupId⟩ :: passBoth)
  let plainDefense ← beginAttack buffed plainId
  let plain ← finishAttack plainDefense
  let plainLink ← plain.combat.bind CombatChain.activeLink?
  let first ← beginAttack plain arrowId
  let firstLink ← first.combat.bind CombatChain.activeLink?
  let reacting ← advanceForDefensiveReaction first
  let allowed (state : GameState) (restrict : Bool) (card : ObjId) :=
    canPlayCard state opponent card &&
      !(restrict && (state.zone (.player opponent .hand)).contains card)
  let applied := plain.activeEffects.length == 1 && first.activeEffects.isEmpty
  let after ← finishAttack first
  let (reloaded, secondId) ← placeCard after payer .arsenal arrow
  let second ← beginAttack reloaded secondId
  let secondLink ← second.combat.bind CombatChain.activeLink?
  let secondReaction ← advanceForDefensiveReaction second
  return applied && linkAttackPower plain plainLink == 3 &&
    linkAttackPower first firstLink == (3 + bonus).toNat &&
    !allowed reacting applied handId && allowed reacting applied arsenalId &&
    linkAttackPower second secondLink == 3 && allowed secondReaction false handId

#guard nextArrowRestrictionScenario 3 == some true
#guard nextArrowRestrictionScenario 2 == some true
#guard nextArrowRestrictionScenario 1 == some true

end FabTest.CruRangerSimulations
