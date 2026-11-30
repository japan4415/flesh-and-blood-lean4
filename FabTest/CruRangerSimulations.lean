module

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

-- CRU122 checks that an arrow was face up just before it was played from
-- arsenal, and sacrifices equipment as a separate paid action (CR 3.3, 5.2, 8.3.3).
private def grantGoAgainIfFaceUp (state : GameState) (card : ObjId) (turn : Nat) :
    GameState :=
  if state.turn == turn && (state.zone (.player payer .arsenal)).contains card &&
      (state.obj? card).any (fun obj => !obj.faceDown) &&
      (state.objectFace? card).any (·.hasSubtype .arrow) then
    applyChainLinkMod state payer card [] (.nextCardPlayed arrows) (.grantKeyword .goAgain) .thisTurn
  else state

private def arsenalEquipmentScenario (faceUp fresh : Bool) : Option Bool := do
  let boots : CardDef :=
    { id := ⟨"simulation-face-up-arsenal-boots"⟩
      front := { name := "Test ranger equipment", types := [.equipment], subtypes := [.legs]
                 defense := some 2, keywords := [.bladeBreak]
                 abilities := [.activated .action false { actionPoints := 1, resources := 2 }
                   [{ cost := .destroySelf }] none true { body := .nop }] } }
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
  let turnBoard := { resolved with turn := if fresh then resolved.turn else resolved.turn + 1 }
  let prepared := grantGoAgainIfFaceUp turnBoard arrowId resolved.turn
  let attacked ← beginAttack prepared arrowId >>= finishAttack
  let link ← attacked.combat.bind CombatChain.activeLink?
  let destroyed (state : GameState) :=
    (state.zone (.player payer .graveyard)).any (fun id =>
      (state.cardDefOf? id).any (·.id == boots.id))
  return destroyed broken && destroyed paid && (paid.poolOf payer).actionPoints == 0 &&
    (resolved.poolOf payer).actionPoints == 1 && (resolved.poolOf payer).resources == 2 &&
    link.playedFromArsenal && linkHasKeyword attacked link .goAgain == (faceUp && fresh) &&
    (attacked.poolOf payer).actionPoints == (if faceUp && fresh then 1 else 0)

#guard arsenalEquipmentScenario true true == some true
#guard arsenalEquipmentScenario false true == some true
#guard arsenalEquipmentScenario true false == some true

private def advanceForDefensiveReaction (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: passBoth)

-- CRU123 distinguishes a face-up placement from turning an arsenal card
-- face up, and watches action cards until the damaged hero's next turn ends
-- (CR 3.3, 6.6, 7.4, 8.5.7).
private def chargeForActionPlay (state : GameState) (source : ObjId)
    (watch : Option (PlayerId × Nat)) (actor : PlayerId) (played : CardDef) : GameState :=
  if played.front.hasType .action &&
      watch.any (fun (target, lastTurn) => target == actor && state.turn <= lastTurn) then
    (execPrim state payer source [] (.loseLife (.seated actor) (.const 1))).1
  else state

private def arsenalArrowPenaltyScenario (entryFaceUp hits expired : Bool) : Option Bool := do
  let bow := bowFixture []
  let base := arrowFixture "Test watched arsenal arrow" 5
  let arrow := { base with front := { base.front with
    cost := some { actionPoints := 1, resources := 1 }
    abilities := [.triggered .onArsenalFaceUp false none none { body := .nop }] } }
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
  let (ready, watchedAction) ← placeInHand withArsenalDefense opponent regular
  let arsenal := Zone.player payer .arsenal
  let (moved, id) ← moveObj ready arrowId arsenal .top (!entryFaceUp)
  let entry := Event.moved arrowId id (.player payer .hand) arsenal
  let triggered := queueRuleEventTriggers moved [entry]
  let turnedUp := updateSingleObject moved id (fun obj => { obj with faceDown := false })
  let revealed := queueRuleEventTriggers turnedUp [.revealed payer id arrow.id]
  let turnBoard := { turnedUp with turn := if expired then turnedUp.turn + 1 else turnedUp.turn }
  let defending ← beginAttack turnBoard id
  let reacting ← advanceForDefensiveReaction defending
  let defendable (candidate : ObjId) :=
    canPlayCard reacting opponent candidate &&
      !(defending.turn == moved.turn &&
        triggered.pendingTriggers.any (·.source == id) && candidate == arsenalId)
  let shielded := if hits then defending else
    (execPrim defending opponent id [] (.preventDamageOnce .controller (.const 5))).1
  let resolved ← finishAttack shielded
  let link ← resolved.combat.bind CombatChain.activeLink?
  let watch := if link.hit then some (link.defender, resolved.turn + 1) else none
  let closed := (closeCombatChainStep resolved).1
  let nextTurn := { closed with
    active := some opponent, turn := closed.turn + 1, pending := [.priority opponent 0] }
  let nextTurn := nextTurn.setPool opponent { actionPoints := 1 }
  let played ← runActions nextTurn [⟨.player opponent, .playCard watchedAction⟩]
  let penalized := chargeForActionPlay played arrowId watch opponent regular
  let again := chargeForActionPlay penalized arrowId watch opponent regular
  let defense := chargeForActionPlay played arrowId watch opponent reaction
  let expiry := chargeForActionPlay { played with turn := played.turn + 1 } arrowId watch opponent regular
  let other := chargeForActionPlay played arrowId watch payer regular
  let now := chargeForActionPlay resolved arrowId watch opponent regular
  let life := played.lifeOf opponent
  let tax := if hits then 1 else 0
  return (triggered.pendingTriggers.map (·.source)) == (if entryFaceUp then [id] else []) &&
    revealed.pendingTriggers.isEmpty && canPlayCard reacting opponent arsenalId &&
    defendable handId && defendable arsenalId == (!entryFaceUp || expired) &&
    link.hit == hits && now.lifeOf opponent == resolved.lifeOf opponent - tax &&
    penalized.lifeOf opponent == life - tax && again.lifeOf opponent == life - 2 * tax &&
    defense.lifeOf opponent == life && expiry.lifeOf opponent == life && other.lifeOf payer == 30

#guard arsenalArrowPenaltyScenario true true false == some true
#guard arsenalArrowPenaltyScenario false true false == some true
#guard arsenalArrowPenaltyScenario true false false == some true
#guard arsenalArrowPenaltyScenario true true true == some true

-- CRU124 grants each qualifying arrow a hit-triggered defending-player
-- discard and can separately reload an empty arsenal (CR 3.3, 7.5, 8.3.12, 8.5.5).
private def applyArrowDiscard (state : GameState) (turn : Nat) : GameState :=
  match state.combat.bind CombatChain.activeLink? with
  | some link =>
    if state.turn == turn && link.attacker == payer &&
        (link.attack.bind state.characteristics).any (·.subtypes.contains .arrow) then
      applyChainLinkMod state payer (link.attack.getD ⟨0⟩) [] (.obj .currentAttack)
        (.grantTrigger .onHitHero none (.prim (.discardChoice .defendingHero .any (.const 1))))
        .thisChainLink
    else state
  | none => state

private def arrowDiscardScenario (hits expired : Bool) : Option Bool := do
  let setup : CardDef :=
    { id := ⟨"simulation-arrow-discard-setup"⟩
      front := { name := "Test reload action", types := [.action], keywords := [.goAgain]
                 cost := some { actionPoints := 1 }
                 playEffect := some { body := .prim (.reload .controller) } } }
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
  let noArrow ← beginAttack decline plainId
  let plainAttack := applyArrowDiscard noArrow loaded.turn
  let flags := { loaded with turn := if expired then loaded.turn + 1 else loaded.turn }
  let defending ← beginAttack flags loadedArrow
  let buffed := applyArrowDiscard defending loaded.turn
  let shielded := if hits then buffed else
    (execPrim buffed opponent loadedArrow [] (.preventDamageOnce .controller (.const 3))).1
  let damaged ← runActions shielded (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let checked := (loaded.obj? loadedArrow).any (·.faceDown) && (decline.zone arsenal).isEmpty &&
    (loaded.poolOf payer).actionPoints == 1 &&
    (plainAttack.combat.bind CombatChain.activeLink?).all (·.grantedAbilities.isEmpty)
  if !hits || expired then return checked && damaged.pendingTriggers.isEmpty
  else
    let [trigger] ← some damaged.pendingTriggers | none
    let selecting ← runActions damaged ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
    let choice : Action := ⟨.player opponent, .pickDiscardCard second⟩
    let resolved ← runActions selecting [choice]
    return checked && (legalActions selecting).contains choice &&
      !(legalActions selecting).contains ⟨.player payer, .pickDiscardCard second⟩ &&
      resolved.zone (.player opponent .hand) == [first] &&
      (resolved.zone (.player opponent .graveyard)).length == 1

#guard arrowDiscardScenario true false == some true
#guard arrowDiscardScenario false false == some true
#guard arrowDiscardScenario true true == some true

-- CRU125 requires an earlier damage event in the current turn and prevents
-- one whole later damage event (CR 5.1, 6.4, 8.5.3).
private def tookDamage (player : PlayerId) (turn : Nat) (history : List (Nat × Event)) : Bool :=
  history.any fun
    | (atTurn, .damageDealt target _ amount) => atTurn == turn && player == target && amount > 0
    | _ => false

private def preventWholeEvent (state : GameState) (source : ObjId)
    (watchedTurn : Option Nat) (player : PlayerId) (kind : DamageKind) (damage : Nat)
    (applyFirst : Bool := true) :
    GameState × Option Nat :=
  let applies := watchedTurn == some state.turn && player == payer && damage > 0
  if !applies then ((applyDamageWithPrevention state player kind damage).1, watchedTurn) else
    let id := state.nextTimestamp
    let prepared := (execPrim state payer source []
      (.preventDamageOnce .controller (.const damage))).1
    let priority := if applyFirst then [id] else []
    let result := applyReplacementPipeline priority (activeDamageReplacements prepared player)
      { event := .damage player kind damage }
    let settled := (settleDamage prepared player kind result).1
    let final := { settled with activeReplacements := settled.activeReplacements.filter (·.id != id) }
    (final, if result.usedIds.contains id then none else watchedTurn)

private def fullDamagePreventionScenario (prior next : DamageKind) : Option Bool := do
  let instant : CardDef :=
    { id := ⟨"simulation-full-damage-prevention"⟩
      front := { name := "Test damage prevention", types := [.instant]
                 cost := some { resources := 1 } } }
  let (initial, id) ← placeInHand (rangerBoard [instant]) payer instant
  let (damaged, log) := applyDamageWithPrevention initial payer prior 2
  let (_, loss, _) := execPrim initial payer id [] (.loseLife .controller (.const 2))
  let current := log.map (damaged.turn, ·)
  let older := log.map (damaged.turn - 1, ·)
  let hpLoss := loss.map (damaged.turn, ·)
  let legal (history : List (Nat × Event)) :=
    canPlayCard damaged payer id && tookDamage payer damaged.turn history
  let played ← if legal current then
    runActions damaged (⟨.player payer, .playCard id⟩ :: passBoth)
    else none
  let watch := some played.turn
  let (opponentDamaged, retained) := preventWholeEvent played id watch opponent next 2
  let (zero, stillRetained) := preventWholeEvent opponentDamaged id retained payer next 0
  let (prevented, consumed) := preventWholeEvent zero id stillRetained payer next 19
  let (later, _) := preventWholeEvent prevented id consumed payer next 2
  let (expired, _) := preventWholeEvent { played with turn := played.turn + 1 } id watch payer next 2
  let shield := (execPrim played payer id [] (.preventDamageOnce .controller (.const 1))).1
  let (otherFirst, waiting) := preventWholeEvent shield id watch payer next 1 false
  let (installedFirst, fired) := preventWholeEvent shield id watch payer next 1
  return !legal older && !legal hpLoss && !tookDamage opponent damaged.turn current &&
    (played.poolOf payer).resources == 3 && retained == watch && stillRetained == watch &&
    consumed.isNone && prevented.lifeOf payer == 28 && prevented.lifeOf opponent == 28 &&
    later.lifeOf payer == 26 && expired.lifeOf payer == 26 &&
    waiting == watch && otherFirst.activeReplacements.isEmpty &&
    fired.isNone && installedFirst.activeReplacements.length == 1

#guard fullDamagePreventionScenario .physical .arcane == some true
#guard fullDamagePreventionScenario .arcane .generic == some true
#guard fullDamagePreventionScenario .generic .physical == some true

-- CRU126–CRU128 are played from arsenal and give the attacker a single
-- payment choice before the corresponding effect is applied (CR 5.1, 6.6, 7.4).
private inductive TrapPenalty where
  | silenceHit
  | dealDamage
  | reducePower
deriving DecidableEq, Repr

private def resolveTrapChoice (state : GameState) (source : ObjId)
    (penalty : TrapPenalty) (pay : Bool) : Option (GameState × Bool) := do
  if pay then
    let paid ← spendAssetCost state payer { resources := 1 }
    return (paid, false)
  else
    match penalty with
    | .silenceHit => return (state, true)
    | .dealDamage => return ((applyDamageWithPrevention state payer .generic 2).1, false)
    | .reducePower =>
      return (applyChainLinkMod state opponent source [] (.obj .currentAttack)
        (.addPower (.const (-2))) .thisChainLink, false)

private def isPrintedHitTrigger (state : GameState) (pending : PendingTrigger) : Bool :=
  let ability := (state.objectFace? pending.source).bind (·.abilities[pending.abilityIdx]?)
  match ability with
  | some (.triggered trigger _ _ _ _) =>
    match trigger with
    | .onHit | .onHitHero | .onCrush | .onWeaponAttackHit | .onAttackActionHit
    | .onConsecutiveHitLink _ => true
    | _ => false
  | _ => false

private def trapScenario (penalty : TrapPenalty) (pay prevent : Bool) : Option Bool := do
  let armor : Nat := match penalty with
    | .silenceHit => 4
    | .dealDamage => 3
    | .reducePower => 2
  let trap : CardDef :=
    { id := ⟨"simulation-arsenal-only-trap"⟩
      front := { name := "Test trap", types := [.defenseReaction], subtypes := [.trap]
                 defense := some armor } }
  let buff : Effect := .prim (.gainLife .controller (.const 1))
  let strike : CardDef :=
    { id := ⟨"simulation-trapped-attack"⟩
      front := { name := "Test attack", types := [.action], subtypes := [.attack], power := some 6
                 cost := some { actionPoints := 1 }
                 abilities := [.triggered .onHit false none none { body := buff }] } }
  let watcher : CardDef :=
    { id := ⟨"simulation-damage-not-hit-trigger"⟩
      front := { name := "Test damage watcher", types := [.action], subtypes := [.item]
                 abilities := [.triggered .onControllerDamaged false none none
                   { body := buff }] } }
  let initial := rangerBoard [trap, strike, watcher]
  let (withWatcher, watcherId) ← placeCard initial opponent .permanent watcher
  let (withAttack, id) ← placeInHand withWatcher payer strike
  let (withHand, handId) ← placeInHand withAttack opponent trap
  let (ready, arsenalId) ← placeCard withHand opponent .arsenal trap
  let defending ← beginAttack ready id
  let reacting ← advanceForDefensiveReaction defending
  let canPlayTrap (id : ObjId) :=
    (reacting.zone (.player opponent .arsenal)).contains id && canPlayCard reacting opponent id
  let placed ← runActions reacting ([⟨.player payer, .pass⟩,
    ⟨.player opponent, .playCard arsenalId⟩] ++ passBoth.reverse)
  let link ← placed.combat.bind CombatChain.activeLink?
  let source ← link.defending.head?
  let guard := if prevent then
    (execPrim placed payer id [] (.preventDamageOnce .controller (.const 2))).1
    else placed
  let (prepared, suppress) ← resolveTrapChoice guard source penalty pay
  let noFunds := guard.setPool payer {}
  let damaged ← runActions prepared passBoth
  let final ← damaged.combat.bind CombatChain.activeLink?
  let triggers := if suppress then damaged.pendingTriggers.filter (!isPrintedHitTrigger damaged ·)
    else damaged.pendingTriggers
  let expectedPower := if penalty == .reducePower && !pay then 4 else 6
  let life := if penalty == .dealDamage && !pay && !prevent then 28 else 30
  return !canPlayTrap handId && canPlayTrap arsenalId && linkTotalDefense placed link == armor &&
    (resolveTrapChoice noFunds source penalty true).isNone &&
    (prepared.poolOf payer).resources == (if pay then 3 else 4) &&
    damaged.lifeOf payer == life && final.damageDealt == expectedPower - armor &&
    damaged.lifeOf opponent == 30 - Int.ofNat final.damageDealt &&
    damaged.pendingTriggers.length == 2 && triggers.any (·.source == watcherId) &&
    triggers.length == (if penalty == .silenceHit && !pay then 1 else 2)

#guard trapScenario .silenceHit true false == some true
#guard trapScenario .silenceHit false false == some true
#guard trapScenario .dealDamage true false == some true
#guard trapScenario .dealDamage false false == some true
#guard trapScenario .dealDamage false true == some true
#guard trapScenario .reducePower true false == some true
#guard trapScenario .reducePower false false == some true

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
