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
  let ordered ← runActions hit ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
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

end FabTest.CruNinjaSimulations
