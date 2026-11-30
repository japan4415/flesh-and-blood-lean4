module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Crucible of War Ninja rule simulations -/

namespace FabTest.CruNinjaSimulations

open Fab FabTest.CruSimulationFixtures

private def combatBoard (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer
    { actionPoints := 2, resources := 1 }

private def beginAttack (state : GameState) (attack : ActionKind) : Option GameState :=
  runActions state (⟨.player payer, attack⟩ :: (passBoth ++ passBoth))

private def resolveOnlyTrigger (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  if trigger.controller != payer then none else
    runActions state ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def handDefenseAgainstSmallAttacks (state : GameState) (hero : PlayerId)
    (link : ChainLink) (card : ObjId) : Bool :=
  canDefendWith state link link.defender card &&
    !(link.attackSource.isNone && linkAttackPower state link <= 2 &&
      (link.attack.bind state.characteristics).any (fun chars =>
        chars.controller == hero && chars.types.contains .action && chars.subtypes.contains .attack) &&
      (state.zone (.player link.defender .hand)).contains card)

-- CRU047 motivates live-power defense eligibility and the first attack-action hit each turn
-- (CR 6.6.5, 7.3, 7.5).
private def firstAttackActionHitScenario : Option Bool := do
  let hero : CardDef :=
    { id := ⟨"simulation-small-attacks-hero"⟩
      front := { name := "Test hero", types := [.hero], subtypes := [.young]
                 intellect := some 4, life := some 17
                 abilities := [.triggered .onAttackActionHit false (some 1) none
                   { body := .grant (.nextAttack .any) (.addPower (.const 1)) .thisTurn }] } }
  let strike : CardDef :=
    { id := ⟨"simulation-small-attack"⟩
      front := { name := "Test attack", types := [.action], subtypes := [.attack]
                 power := some 2, cost := some { actionPoints := 1 }, keywords := [.goAgain] } }
  let blocker : CardDef :=
    { id := ⟨"simulation-ninja-hand-blocker"⟩
      front := { name := "Test hand blocker", types := [.action], defense := some 3 } }
  let armor : CardDef :=
    { id := ⟨"simulation-ninja-armor"⟩
      front := { name := "Test armor", types := [.equipment], subtypes := [.head]
                 defense := some 1 } }
  let weapon : CardDef :=
    { id := ⟨"simulation-small-weapon"⟩
      front := { name := "Test weapon", types := [.weapon], subtypes := [.dagger, .oneHanded]
                 power := some 2, keywords := [.goAgain]
                 abilities := [.activated .action false { actionPoints := 1 } [] none false
                   { body := .prim .weaponAttack }] } }
  let (withHero, heroId) ← placeCard (combatBoard [hero, strike, blocker, armor, weapon])
    payer .hero hero
  let (withWeapon, weaponId) ← placeCard withHero payer .weapon weapon
  let (withArmor, armorId) ← placeCard withWeapon opponent .head armor
  let (withHandBlock, blockId) ← placeInHand withArmor opponent blocker
  let (ready, strikeId) ← placeInHand withHandBlock payer strike
  let defending ← beginAttack ready (.playCard strikeId)
  let link ← defending.combat.bind CombatChain.activeLink?
  let strongerLink := { link with powerBonus := 1 }
  let defendingWeapon ← beginAttack ready (.attackWeapon weaponId)
  let weaponLink ← defendingWeapon.combat.bind CombatChain.activeLink?
  let finish := ⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth)
  let weaponHit ← runActions defendingWeapon finish
  let hit ← runActions defending finish
  let trigger ← hit.pendingTriggers.head?
  let ordered ← resolveOnlyTrigger hit
  let resolved ← runActions ordered passBoth
  let nextWeapon ← beginAttack resolved (.attackWeapon weaponId)
  let nextWeaponLink ← nextWeapon.combat.bind CombatChain.activeLink?
  let afterWeapon ← runActions nextWeapon (finish ++ passBoth)
  let (secondHand, secondId) ← placeInHand afterWeapon payer strike
  let secondAttack ← beginAttack secondHand (.playCard secondId)
  let secondLink ← secondAttack.combat.bind CombatChain.activeLink?
  let secondHit ← runActions secondAttack finish
  let blockedDamage := finishCombatDamage defending (link.attack.getD strikeId) 0 []
  let (cleanup, _) ← (advance 64 { secondHit with pending := [.endTurnCleanup payer] } []).toOption
  return !handDefenseAgainstSmallAttacks defending payer link blockId &&
    handDefenseAgainstSmallAttacks defending payer link armorId &&
    handDefenseAgainstSmallAttacks defending payer strongerLink blockId &&
    handDefenseAgainstSmallAttacks defending opponent link blockId &&
    handDefenseAgainstSmallAttacks defendingWeapon payer weaponLink blockId &&
    blockedDamage.pendingTriggers.isEmpty && weaponHit.pendingTriggers.isEmpty &&
    hit.attackActionHitsThisTurn == [payer] && hit.pendingTriggers.length == 1 &&
    trigger.source == heroId && linkAttackPower nextWeapon nextWeaponLink == 3 &&
    linkAttackPower secondAttack secondLink == 2 && secondHit.pendingTriggers.isEmpty &&
    secondHit.attackActionHitsThisTurn == [payer, payer] && cleanup.attackActionHitsThisTurn.isEmpty

#guard firstAttackActionHitScenario == some true

-- CRU051–CRU052 motivate queuing on defense declaration, checking the defense
-- again at resolution, and destroying the weapon on chain close (CR 1.4.3, 6.6, 7.3, 7.7).
private def weaponMarkedAtDefense (state : GameState) (link : ChainLink)
    (blocker : ObjId) : Option ObjId := do
  let weapon ← link.attackSource
  let defense ← objEffectiveDefense state blocker
  if link.defending.contains blocker && Int.ofNat (linkAttackPower state link) < defense then
    some weapon
  else none

private def delayedWeaponBreakScenario (firstDefense secondDefense : Int)
    (beforeDefense response : Int) (breaks : Bool) : Option Bool := do
  let weapon : CardDef :=
    { id := ⟨"simulation-delayed-weapon-break"⟩
      front := { name := "Test weapon", types := [.weapon], subtypes := [.dagger, .oneHanded]
                 power := some 2, keywords := [.goAgain]
                 abilities := [.activated .action true { actionPoints := 1, resources := 1 }
                   [] none false { body := .prim .weaponAttack }] } }
  let blocker (name : String) (defense : Int) : CardDef :=
    { id := ⟨name⟩, front := { name, types := [.action], defense := some defense } }
  let first := blocker "Test first defender" firstDefense
  let second := blocker "Test second defender" secondDefense
  let (equipped, weaponId) ← placeCard (combatBoard [weapon, first, second]) payer .weapon weapon
  let (withFirst, firstId) ← placeInHand equipped opponent first
  let (ready, secondId) ← placeInHand withFirst opponent second
  let boost (state : GameState) (id : Nat) (amount : Int) :=
    { state with activeEffects := state.activeEffects ++
      [{ id, source := weaponId, controller := payer, target := .obj weaponId
         op := .addPower amount, duration := .thisTurn, timestamp := ⟨id⟩ }] }
  let armed := boost ready 1 beforeDefense
  let defending ← beginAttack armed (.attackWeapon weaponId)
  let firstBlocked ← runActions defending [⟨.player opponent, .defendCard firstId⟩]
  let firstLink ← firstBlocked.combat.bind CombatChain.activeLink?
  let firstOnChain ← firstLink.defendingFromHand.head?
  let blocked ← runActions firstBlocked [⟨.player opponent, .defendCard secondId⟩]
  let link ← blocked.combat.bind CombatChain.activeLink?
  let secondOnChain ← link.defendingFromHand.head?
  let firstTrigger := weaponMarkedAtDefense firstBlocked firstLink firstOnChain
  let secondTrigger := weaponMarkedAtDefense blocked link secondOnChain
  let answered := boost blocked 2 response
  let marked := (firstTrigger.bind fun _ => weaponMarkedAtDefense answered link firstOnChain).or
    (secondTrigger.bind fun _ => weaponMarkedAtDefense answered link secondOnChain)
  let raised := boost answered 3 4
  let finish := ⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth)
  let resolved ← runActions raised finish
  let resolvedLink ← resolved.combat.bind CombatChain.activeLink?
  let (closed, events) := closeCombatChainStep resolved
  let returned := events.findSome? fun
    | .moved previous current .combatChain (.player owner .weapon) =>
      if owner == payer && previous == weaponId then some current else none
    | _ => none
  let toDestroy := marked.bind fun _ => returned
  let settled := (destroyManyObjs closed toDestroy.toList).1
  return marked.isSome == breaks && resolved.locate weaponId == some .combatChain &&
    returned.isSome &&
    linkTotalDefense blocked link == (firstDefense + secondDefense).toNat &&
    linkAttackPower resolved resolvedLink == (6 + beforeDefense + response).toNat &&
    linkHasKeyword resolved resolvedLink .goAgain && (resolved.poolOf payer).resources == 0 &&
    (settled.zone (.player payer .weapon)).isEmpty == breaks &&
    ((settled.zone (.player payer .graveyard)).any (fun id =>
      (settled.cardDefOf? id).any (·.id == weapon.id))) == breaks && settled.combat.isNone

#guard delayedWeaponBreakScenario 3 0 0 0 true == some true
#guard delayedWeaponBreakScenario 2 2 0 0 false == some true
#guard delayedWeaponBreakScenario 3 2 1 0 false == some true
#guard delayedWeaponBreakScenario 3 0 0 2 false == some true

-- CRU053 motivates a voluntary destruction on a qualifying hit, with a turn-long
-- grant that can apply to the attack that just hit (CR 6.6, 7.5, 8.3.5, 8.3.6).
private def grantComboGoAgain (state : GameState) (source : ObjId) (turn : Nat) : GameState :=
  if state.turn != turn then state else
  match state.combat.bind CombatChain.activeLink? with
  | some link =>
    let controlledAction := (link.attack.bind state.characteristics).any fun chars =>
      chars.controller == payer && chars.types.contains .action && chars.subtypes.contains .attack
    if link.attackSource.isNone && controlledAction && linkHasKeyword state link .combo then
      applyChainLinkMod state payer source [] (.obj .currentAttack) (.grantKeyword .goAgain)
        .thisChainLink
    else state
  | none => state

private def resolveComboEquipment (state : GameState) (source : ObjId) (accept : Bool) :
    GameState × Option Nat :=
  let qualified := (state.combat.bind CombatChain.activeLink?).any fun link =>
    attackActionHitController? state link == some payer &&
      (link.attack.bind state.characteristics).any (fun chars =>
        chars.supertypes.contains (.class_ .ninja))
  if !qualified || !accept || !(state.zone (.player payer .legs)).contains source then (state, none)
  else
    let (destroyed, _) := destroyManyObjs state [source]
    (grantComboGoAgain destroyed source state.turn, some state.turn)

private def comboEquipmentScenario (ninja combo hit accept : Bool) : Option Bool := do
  let boots : CardDef :=
    { id := ⟨"simulation-combo-equipment"⟩
      front := { name := "Test combo equipment", types := [.equipment], subtypes := [.legs]
                 defense := some 1, keywords := [.battleworn] } }
  let attack (name : String) (isNinja hasCombo : Bool) : CardDef :=
    { id := ⟨name⟩
      front := { name, types := [.action], subtypes := [.attack], power := some 2
                 supertypes := if isNinja then [.class_ .ninja] else []
                 keywords := if hasCombo then [.combo] else []
                 cost := some { actionPoints := 1 } } }
  let current := attack "Test current strike" ninja combo
  let next := attack "Test later combo" false true
  let plain := attack "Test later normal strike" true false
  let (equipped, source) ← placeCard (combatBoard [boots, current, next, plain]) payer .legs boots
  let (wornOnChain, wornId) ← moveObj equipped source .combatChain .top false
  let worn := (applyEquipmentWear wornOnChain wornId).1
  let (withCurrent, currentId) ← placeInHand equipped payer current
  let (withNext, nextId) ← placeInHand withCurrent payer next
  let (ready, plainId) ← placeInHand withNext payer plain
  let shielded := if hit then ready else
    (execPrim ready payer currentId [] (.preventNextDamage .opposingHero (.const 2) .thisTurn)).1
  let defending ← beginAttack shielded (.playCard currentId)
  let damaged ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let (resolved, grantedTurn) := resolveComboEquipment damaged source accept
  let finished ← runActions resolved passBoth
  let currentLink ← finished.combat.bind CombatChain.activeLink?
  let following ← beginAttack finished (.playCard nextId)
  let followingPlain ← beginAttack finished (.playCard plainId)
  let applyAt (state : GameState) := grantedTurn.elim state (grantComboGoAgain state source)
  let nextLink ← (applyAt following).combat.bind CombatChain.activeLink?
  let plainLink ← (applyAt followingPlain).combat.bind CombatChain.activeLink?
  let expired := applyAt { following with turn := following.turn + 1 }
  let expiredLink ← expired.combat.bind CombatChain.activeLink?
  let spent := ninja && hit && accept
  return objEffectiveDefense worn wornId == some 0 && (worn.zone (.player payer .legs)).contains wornId &&
    (resolved.zone (.player payer .legs)).isEmpty == spent &&
    grantedTurn.isSome == spent && currentLink.hit == hit &&
    linkHasKeyword finished currentLink .goAgain == (spent && combo) &&
    (finished.poolOf payer).actionPoints == (if spent && combo then 2 else 1) &&
    linkHasKeyword (applyAt following) nextLink .goAgain == spent &&
    !linkHasKeyword (applyAt followingPlain) plainLink .goAgain &&
    !linkHasKeyword expired expiredLink .goAgain

#guard comboEquipmentScenario true true true true == some true
#guard comboEquipmentScenario true false true true == some true
#guard comboEquipmentScenario true true true false == some true
#guard comboEquipmentScenario true true false true == some true
#guard comboEquipmentScenario false true true true == some true

private def beginActionPhase (state : GameState) (player : PlayerId) (turn : Nat) :
    Option GameState :=
  let ready := { state with
    turn, active := some player, phase := .startPhase, pending := [.actionPhaseStart player] }
  ((advance 64 ready []).toOption).map Prod.fst

-- CRU054 and CRU075 motivate a cost-based defense restriction on a Combo link
-- and a source that continues to prevent damage until its second owner action phase
-- (CR 4.3, 6.4, 7.3.2, 7.5, 8.3.6).
private def minimumCostComboDefense (state : GameState) (link : ChainLink)
    (combo : Condition) (id : ObjId) : Bool :=
  canDefendWith state link link.defender id &&
    (!(link.attack.any (fun attack => evalCondition state link.attacker attack false combo)) ||
      link.linkId.n <= (((state.characteristics id).bind (·.cost)).map (·.resources)).getD 0)

private def applyBalancePrevention (state : GameState) (token : ObjId) (player : PlayerId)
    (kind : DamageKind) (damage : Nat) : GameState :=
  let shielded :=
    if (state.zone (.player player .permanent)).contains token then
      (execPrim state player token [] (.preventDamageOnce .controller (.const 1))).1
    else state
  (applyDamageWithPrevention shielded player kind damage).1

private def costRestrictedComboScenario (correctOpener hits : Bool) : Option Bool := do
  let balance := CounterKind.named "balance"
  let predecessor := "Test combo opener"
  let combo := Condition.prevChainLinkNamed predecessor
  let aura : CardDef :=
    { id := ⟨"simulation-balance-aura"⟩
      front := { name := "Test balance aura", types := [.token], subtypes := [.aura]
                 abilities := [.triggered .onStartOfActionPhase false none none
                   { body := .ifThen (.sourceCounterLt balance 1) (.prim (.destroy .self_))
                       (.prim (.removeCounter .self_ balance (.const 1))) }] } }
  let opener : CardDef :=
    { id := ⟨"simulation-cost-combo-opener"⟩
      front := { name := if correctOpener then predecessor else "Test unrelated opener"
                 types := [.action], subtypes := [.attack], power := some 1
                 cost := some { actionPoints := 1 }, keywords := [.goAgain] } }
  let strike : CardDef :=
    { id := ⟨"simulation-cost-combo-attack"⟩
      front := { name := "Test combo strike", types := [.action], subtypes := [.attack]
                 power := some 2, cost := some { actionPoints := 1 }, keywords := [.combo]
                 abilities := [.triggered .onHit false none (some combo)
                   { body := .prim (.createToken .controller aura.id 1) }] } }
  let blocker (name : String) (cost : Nat) : CardDef :=
    { id := ⟨name⟩
      front := { name, types := [.action], cost := some { resources := cost }
                 defense := some 2 } }
  let cheap := blocker "Test defense below link count" 1
  let equal := blocker "Test defense equal to link count" 2
  let armor : CardDef :=
    { id := ⟨"simulation-cost-combo-armor"⟩
      front := { name := "Test armor", types := [.equipment], subtypes := [.head]
                 defense := some 1 } }
  let start := combatBoard [aura, opener, strike, cheap, equal, armor]
  let (withOpener, openerId) ← placeInHand start payer opener
  let (withStrike, strikeId) ← placeInHand withOpener payer strike
  let (withCheap, cheapId) ← placeInHand withStrike opponent cheap
  let (withEqual, equalId) ← placeInHand withCheap opponent equal
  let (ready, armorId) ← placeCard withEqual opponent .head armor
  let held := (execPrim ready payer openerId [] (.preventDamageOnce .opposingHero (.const 1))).1
  let first ← beginAttack held (.playCard openerId)
  let finish := ⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth)
  let firstMiss ← runActions first (finish ++ passBoth)
  let prior ← firstMiss.combat.bind CombatChain.activeLink?
  let defending ← beginAttack firstMiss (.playCard strikeId)
  let link ← defending.combat.bind CombatChain.activeLink?
  let low := minimumCostComboDefense defending link combo cheapId
  let same := minimumCostComboDefense defending link combo equalId
  let noCost := minimumCostComboDefense defending link combo armorId
  let damageBoard ← if hits then some defending else
    runActions defending [⟨.player opponent, .defendCard equalId⟩]
  let damaged ← runActions damageBoard finish
  let checked := !prior.hit && link.linkId.n == 2 &&
    low == !correctOpener && same && noCost == !correctOpener
  let zone := Zone.player payer .permanent
  if !correctOpener || !hits then
    return checked && damaged.pendingTriggers.isEmpty && (damaged.zone zone).isEmpty
  else
    let summoned ← resolveOnlyTrigger damaged
    let token ← (summoned.zone zone).head?
    let entered := updateSingleObject summoned token (·.addCounterVal balance 1)
    let reduced := applyBalancePrevention (applyBalancePrevention entered token payer .physical 3)
      token payer .arcane 2
    let otherPhase ← beginActionPhase (closeCombatChainStep reduced).1 opponent 4
    let firstPhase ← beginActionPhase otherPhase payer 5
    let depleted ← resolveOnlyTrigger firstPhase
    let underProtection := applyBalancePrevention depleted token payer .generic 2
    let secondPhase ← beginActionPhase underProtection payer 7
    let removed ← resolveOnlyTrigger secondPhase
    let unprotected := applyBalancePrevention removed token payer .physical 2
    return checked && (summoned.zone zone) == [token] &&
      (summoned.cardDefOf? token).any (·.id == aura.id) &&
      reduced.lifeOf payer == 37 && otherPhase.pendingTriggers.isEmpty &&
      (otherPhase.obj? token).any (fun obj => obj.counterCount balance == 1) &&
      (depleted.obj? token).any (fun obj => obj.counterCount balance == 0) &&
      underProtection.lifeOf payer == 36 && (removed.zone zone).isEmpty &&
      unprotected.lifeOf payer == 34

#guard costRestrictedComboScenario true true == some true
#guard costRestrictedComboScenario true false == some true
#guard costRestrictedComboScenario false true == some true

end FabTest.CruNinjaSimulations
