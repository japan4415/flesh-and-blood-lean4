module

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

-- CRU026 motivates selecting equipment by controller and counter after a Crush threshold
-- has been met (CR 6.6.6, 7.5, 8.3.7).
private def crushEquipmentTargets (state : GameState) (link : ChainLink) : List ObjId :=
  if crushTriggered link then
    ((activationArenaZones state).flatMap state.zone).eraseDups.filter fun id =>
      (state.obj? id).any (fun obj => !obj.faceDown && 0 < obj.counterCount .minusOneDefense) &&
        (state.characteristics id).any fun chars =>
          chars.controller == link.defender && chars.types.contains .equipment
  else []

private def resolveCrushEquipment (state : GameState) (link : ChainLink) (target : ObjId) :
    Option GameState :=
  if (crushEquipmentTargets state link).contains target then
    some (destroyManyObjs state [target]).1
  else none

private def crushEquipmentScenario (blockDefense prevented : Int) : Option Bool := do
  let attacker : CardDef :=
    { id := ⟨"simulation-crush-hero-damage"⟩
      front := { name := "Test crush attack", types := [.action], subtypes := [.attack]
                 keywords := [.crush], power := some 8
                 cost := some { actionPoints := 1, resources := 4 } } }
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
    ⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth ++ passBoth
  let damaged ← runActions defending actions
  let link ← damaged.combat.bind CombatChain.activeLink?
  let expectedDamage := (8 - blockDefense - prevented).toNat
  let dealt := link.damageDealt == expectedDamage
  if expectedDamage < 4 then
    return dealt && (crushEquipmentTargets damaged link).isEmpty &&
      (resolveCrushEquipment damaged link eligible).isNone
  let counterless := updateSingleObject damaged eligible (·.clearCounterVal .minusOneDefense)
  let destroyed ← resolveCrushEquipment damaged link eligible
  let graveyard := Zone.player opponent .graveyard
  return dealt && crushEquipmentTargets damaged link == [eligible] &&
    ((destroyed.zone graveyard).any fun id => (destroyed.cardDefOf? id).any (·.id == worn.id)) &&
    destroyed.locate eligible == none && destroyed.locate clean == some (.player opponent .chest) &&
    destroyed.locate own == some (.player payer .head) &&
    (resolveCrushEquipment counterless link eligible).isNone

#guard crushEquipmentScenario 4 0 == some true
#guard crushEquipmentScenario 5 0 == some true
#guard crushEquipmentScenario 4 1 == some true

-- CRU027 motivates validating a single-name selection and reordering the unselected
-- part of a private deck prefix after the Crush threshold (CR 2.7, 3.7, 8.3.7).
private def resolveNamedDeckPrefix (state : GameState) (link : ChainLink)
    (chosen newOrder : List ObjId) : Option GameState := do
  if !crushTriggered link then none else
  let zone := Zone.player link.defender .deck
  let deck := state.zone zone
  let visible := deck.take 5
  if visible.isEmpty then
    if chosen.isEmpty && newOrder.isEmpty then some state else none
  else
    let first ← chosen.head?
    let name ← (state.characteristics first).map (·.name)
    let valid := chosen.eraseDups.length == chosen.length && chosen.all fun id =>
      visible.contains id && (state.characteristics id).any (·.name == name)
    let unselected := visible.filter (fun id => !chosen.contains id)
    if !valid || !newOrder.isPerm unselected then none else
      let (banished, _) := banishManyObjs state link.defender false chosen
      let arranged := newOrder ++ deck.drop 5
      if arranged.isPerm (banished.zone zone) then some (banished.reorder zone arranged) else none

private def sameNameDeckScenario : Option Bool := do
  let entry (id name : String) (pitch : Nat) (color : ColorStrip) : CardDef :=
    { id := ⟨id⟩
      front := { name, types := [.action], pitch := some pitch, color := some color } }
  let red := entry "simulation-same-name-first" "Same name" 1 .red
  let blue := entry "simulation-same-name-second" "Same name" 3 .blue
  let other := entry "simulation-different-name" "Different name" 2 .yellow
  let initial : GameState := { config := GameConfig.ccDuel, cards := ⟨[red, blue, other]⟩ }
  let link : ChainLink :=
    { linkId := ⟨1⟩, attacker := payer, defender := opponent, damageDealt := 4
      attackLki := captureLki initial ⟨0⟩ payer }
  let deck := Zone.player opponent .deck
  let (tail, bottom) ← placeCard initial opponent .deck red
  let (withFifth, fifth) ← placeCard tail opponent .deck other
  let (withFourth, fourth) ← placeCard withFifth opponent .deck other
  let (withThird, third) ← placeCard withFourth opponent .deck blue
  let (withSecond, second) ← placeCard withThird opponent .deck other
  let (ready, first) ← placeCard withSecond opponent .deck red
  let result ← resolveNamedDeckPrefix ready link [first, third] [fifth, second, fourth]
  let partialPick ← resolveNamedDeckPrefix ready link [third] [fifth, first, second, fourth]
  let short ← resolveNamedDeckPrefix withFifth link [bottom] [fifth]
  let empty ← resolveNamedDeckPrefix initial link [] []
  let banished := Zone.player opponent .banished
  let ids := (result.zone banished).filterMap (fun id => (result.cardDefOf? id).map (·.id))
  return ids.isPerm [blue.id, red.id] &&
    (result.zone banished).all (fun id => (result.obj? id).any (fun obj => !obj.faceDown)) &&
    result.zone deck == [fifth, second, fourth, bottom] &&
    partialPick.zone deck == [fifth, first, second, fourth, bottom] &&
    short.zone deck == [fifth] && (empty.zone deck).isEmpty &&
    decide (result.physIds.Perm ready.physIds) &&
    (resolveNamedDeckPrefix ready { link with damageDealt := 3 }
      [first, third] [fifth, second, fourth]).isNone &&
    (resolveNamedDeckPrefix ready link [] [first, second, third, fourth, fifth]).isNone &&
    (resolveNamedDeckPrefix ready link [first, second] [third, fourth, fifth]).isNone &&
    (resolveNamedDeckPrefix ready link [first, first] [second, third, fourth, fifth]).isNone &&
    (resolveNamedDeckPrefix ready link [first, bottom] [second, third, fourth, fifth]).isNone &&
    (resolveNamedDeckPrefix ready link [first, third] [bottom, second, fourth]).isNone

#guard sameNameDeckScenario == some true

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

-- CRU028 motivates filtering hit-event triggers by source, including the last-known source
-- of a delayed trigger (CR 1.2.3, 6.6, 7.5).
private def simulatedHitSources (state : GameState) (attack : ObjId) (damage : Nat)
    (restrictingAura : CardId) : List ObjId :=
  let installed := ((installedArenaZones state).flatMap state.zone).any fun id =>
    (state.cardDefOf? id).any (·.id == restrictingAura) &&
      (state.obj? id).any (fun obj => !obj.faceDown)
  let result := finishCombatDamage { state with pendingTriggers := [] } attack damage []
  let generated := result.pendingTriggers
  (generated.filter fun trigger =>
    !installed || !(trigger.sourceLki.types.contains .action &&
                    trigger.sourceLki.subtypes.contains .attack)).map (·.source)

private def hitTriggerSourceScenario (state : GameState) (aura : CardId)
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
  let sources := simulatedHitSources board id 4 aura
  let sourcesOnMiss := simulatedHitSources board id 0 aura
  if !sourcesOnMiss.isEmpty then none
  else return (sources, observer, [id, id, id, observer, oldSource])

private def hitSuppressingAuraScenario (qualified : Bool) : Option Bool := do
  let aura : CardDef :=
    { id := ⟨"simulation-hit-suppression-aura"⟩
      front := { name := "Test aura", types := [.action], subtypes := [.aura]
                 cost := some { actionPoints := 1, resources := 3 }
                 abilities := [.triggered .onEnterArena false none none
                   { body := .ifThen (.zoneCountGe .controller .pitch { minCost := some 3 } 2)
                         (.grant (.hero .controller) (.addIntellect 1) .thisTurn) .nop },
                   .triggered .onStartOfActionPhase false none none
                     { body := .prim (.destroy .self_) }] } }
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
  let (suppressed, observer, _) ← hitTriggerSourceScenario otherPhase aura.id strike watcher
  let ownPhase ← startActionPhase { otherPhase with turn := 5 } payer
  let destroyed ← resolveSingleTrigger ownPhase payer
  let (restored, _, expected) ← hitTriggerSourceScenario destroyed aura.id strike watcher
  return intellect emerged == some (if qualified then 5 else 4) &&
    intellect outsideTurn == some 4 && otherPhase.pendingTriggers.isEmpty &&
    suppressed == [observer] && restored.isPerm expected &&
    (destroyed.zone (.player payer .permanent)).isEmpty &&
    (destroyed.zone (.player payer .graveyard)).any fun id =>
      (destroyed.cardDefOf? id).any (·.id == aura.id)

#guard hitSuppressingAuraScenario true == some true
#guard hitSuppressingAuraScenario false == some true

-- CRU029–CRU031 and CRU038–CRU040 motivate expiration and consumption of
-- class-filtered modifiers on the next attack action (CR 4.3, 6.2, 7.7, 8.3.4).
private def nextGuardianAttackScenario (cost : Nat) (bonus : Int) (dominated : Bool) :
    Option Bool := do
  let guardian : List Supertype := [.class_ .guardian]
  let qualifyingAttack := { CardFilter.attackAction with supertypes := guardian }
  let modifiers := [.prim (.destroy .self_),
    .grant (.nextCardPlayed qualifyingAttack) (.addPower (.const bonus)) .thisTurn]
  let modifiers := if dominated then modifiers ++
    [.grant (.nextCardPlayed qualifyingAttack) (.grantKeyword .dominate) .thisTurn]
    else modifiers
  let aura : CardDef :=
    { id := ⟨"simulation-next-guardian-attack-aura"⟩
      front := { name := "Test bonus aura", types := [.action], subtypes := [.aura]
                 supertypes := guardian, cost := some { actionPoints := 1, resources := cost }
                 abilities := [.triggered .onStartOfActionPhase false none none
                   { body := .seqL modifiers }] } }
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

#guard nextGuardianAttackScenario 9 10 false == some true
#guard nextGuardianAttackScenario 9 9 false == some true
#guard nextGuardianAttackScenario 9 8 false == some true
#guard nextGuardianAttackScenario 2 3 true == some true
#guard nextGuardianAttackScenario 2 2 true == some true
#guard nextGuardianAttackScenario 2 1 true == some true

-- CRU032–CRU037 motivate a restriction scoped to the damaged hero's next action phase
-- (CR 4.3, 6.3.2, 7.5, 8.3.7).
private structure CrushPhase where
  player : PlayerId
  attackTurn : Nat
  actionTurn : Option Nat := none

private def CrushPhase.enter (window : CrushPhase) (state : GameState) : CrushPhase :=
  if window.actionTurn.isNone && window.attackTurn < state.turn &&
      state.phase == .actionPhase && state.active == some window.player then
    { window with actionTurn := some state.turn }
  else window

private def crushPhaseApplies (window : Option CrushPhase) (state : GameState)
    (player : PlayerId) : Bool :=
  window.any fun window =>
    window.player == player && window.actionTurn == some state.turn &&
      state.active == some player && state.phase == .actionPhase

private def isAttackAction (chars : DerivedChars) : Bool :=
  chars.types.contains .action && chars.subtypes.contains .attack

private def restrictLowPowerPlays (window : Option CrushPhase) (state : GameState) :
    List Action :=
  (legalActions state).filter fun
    | ⟨.player player, .playCard id⟩ =>
      !crushPhaseApplies window state player || !(state.characteristics id).any (fun chars =>
        isAttackAction chars && chars.basePower.any (· <= 3))
    | _ => true

private def restrictAdditivePower (window : Option CrushPhase) (state : GameState)
    (id : ObjId) : Option Int := do
  let chars ← state.characteristics id
  if !isAttackAction chars || !crushPhaseApplies window state chars.controller then
    chars.power
  else
    let effects := state.activeEffects.filter fun effect =>
      match effect.op with
      | .addPower value => value <= 0
      | _ => true
    ({ state with activeEffects := effects }.characteristics id).bind (·.power)

private def crushPhaseScenario (playRestriction : Bool) (printedPower prevention : Nat) :
    Option Bool := do
  let crushAttack : CardDef :=
    { id := ⟨"simulation-phase-crush"⟩
      front := { name := "Test crush attack", types := [.action], subtypes := [.attack]
                 power := some printedPower, keywords := [.crush]
                 cost := some { actionPoints := 1, resources := if playRestriction then 3 else 4 } } }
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
  let (damaged, damage) ← attackWithoutDefense shielded crushAttack
  let link ← damaged.combat.bind CombatChain.activeLink?
  let scheduled := if crushTriggered link then some (⟨link.defender, damaged.turn, none⟩ : CrushPhase)
    else none
  let (effectBoard, _) := closeCombatChainStep damaged
  let ready ← startActionPhase { effectBoard with turn := 4 } opponent
  let during := scheduled.map (·.enter ready)
  let nextOwn ← startActionPhase { ready with turn := 6 } opponent
  let nextOther ← startActionPhase { ready with turn := 5 } payer
  let active := 4 <= printedPower - prevention
  let checkedWindow := damage == printedPower - prevention &&
    !crushPhaseApplies scheduled effectBoard opponent &&
    crushPhaseApplies during ready opponent == active &&
    !crushPhaseApplies (during.map (·.enter nextOwn)) nextOwn opponent &&
    !crushPhaseApplies during { ready with phase := .endPhase } opponent &&
    !crushPhaseApplies during nextOther payer
  let effect (id : Nat) (target : ObjId) (op : EffectOp) : ContinuousEffect :=
    { id, source := target, target := .obj target, op, controller := opponent
      timestamp := ⟨id⟩, duration := .thisTurn }
  let modified := { ready with
    activeEffects := [effect 1 lowId (.addPower 4), effect 2 lowId (.subPower 1),
      effect 3 highId (.subPower 2), effect 4 otherId (.addPower 4),
      effect 5 weaponId (.addPower 4), effect 6 nonAttackId (.addPower 4)] }
  let play (id : ObjId) : Action := ⟨.player opponent, .playCard id⟩
  if playRestriction then
    let normallyAllowed := legalActions modified
    let allowed := restrictLowPowerPlays during modified
    let changedBase := { modified with
      activeEffects := modified.activeEffects ++ [effect 7 lowId (.setBasePower 4)] }
    return checkedWindow && normallyAllowed.contains (play lowId) &&
      (allowed.contains (play lowId) == !active) &&
      allowed.contains (play highId) && allowed.contains (play nonAttackId) &&
      allowed.contains ⟨.player opponent, .attackWeapon weaponId⟩ &&
      (restrictLowPowerPlays during changedBase).contains (play lowId)
  else
    let changedBase := { modified with
      activeEffects := modified.activeEffects ++ [effect 7 lowId (.setBasePower 5)] }
    return checkedWindow &&
      restrictAdditivePower during modified lowId == some (if active then 2 else 6) &&
      restrictAdditivePower during changedBase lowId == some (if active then 4 else 8) &&
      restrictAdditivePower during modified highId == some 2 &&
      restrictAdditivePower during modified weaponId == some 7 &&
      restrictAdditivePower during modified nonAttackId == some 7 &&
      restrictAdditivePower during modified otherId == some 7

#guard crushPhaseScenario true 7 3 == some true
#guard crushPhaseScenario true 6 2 == some true
#guard crushPhaseScenario true 5 1 == some true
#guard crushPhaseScenario true 7 4 == some true
#guard crushPhaseScenario false 8 4 == some true
#guard crushPhaseScenario false 7 3 == some true
#guard crushPhaseScenario false 6 2 == some true
#guard crushPhaseScenario false 8 5 == some true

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
