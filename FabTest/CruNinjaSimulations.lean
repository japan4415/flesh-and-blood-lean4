module

import FabTest.CruSimulationFixtures
import FabCards.CRU
meta import FabTest.CruSimulationFixtures
meta import FabCards.CRU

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

-- The first attack-action hit strengthens the next attack, including a weapon attack.
private def firstAttackActionHitScenario : Option Bool := do
  let hero := FabCards.CRU.CRU_047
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
  let defendingWeapon ← beginAttack ready (.attackWeapon weaponId)
  let block : Action := ⟨.player opponent, .defendCard blockId⟩
  let equip : Action := ⟨.player opponent, .defendCard armorId⟩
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
  return linkAttackPower defending link == 2 && link.handDefenseForbiddenAtDeclaration &&
    !(legalFrameActions defending).contains block && (runActions defending [block]).isNone &&
    (runActions defending [equip]).isSome && (runActions defendingWeapon [block]).isSome &&
    blockedDamage.pendingTriggers.isEmpty && weaponHit.pendingTriggers.isEmpty &&
    hit.attackActionHitsThisTurn == [payer] && hit.pendingTriggers.length == 1 &&
    trigger.source == heroId && linkAttackPower nextWeapon nextWeaponLink == 3 &&
    linkAttackPower secondAttack secondLink == 2 && secondHit.pendingTriggers.isEmpty &&
    secondHit.attackActionHitsThisTurn == [payer, payer] && cleanup.attackActionHitsThisTurn.isEmpty

#guard firstAttackActionHitScenario == some true

private def benjiDefenseScenario (initialPower : Int) (piercing : Bool) : Option Bool := do
  let hero := FabCards.CRU.CRU_047
  let strike : CardDef :=
    { id := ⟨"benji-defense-attack"⟩
      front := {
        name := "Test piercing attack", types := [.action], subtypes := [.attack]
        power := some initialPower, keywords := if piercing then [.piercing 1] else []
        cost := some { actionPoints := 1 } } }
  let blocker : CardDef :=
    { id := ⟨"benji-defense-hand"⟩, front := { name := "Test hand block", types := [.action], defense := some 1 } }
  let armor : CardDef :=
    { id := ⟨"benji-defense-equipment"⟩,
      front := { name := "Test armor", types := [.equipment], subtypes := [.head], defense := some 1 } }
  let reaction : CardDef :=
    { id := ⟨"benji-defense-reaction"⟩,
      front := {
        name := "Test defense reaction", types := [.defenseReaction], defense := some 4
        cost := some {} } }
  let (ready, _) ← placeCard (combatBoard [hero, strike, blocker, armor, reaction]) payer .hero hero
  let (ready, armorId) ← placeCard ready opponent .head armor
  let (ready, blockId) ← placeInHand ready opponent blocker
  let (ready, handReaction) ← placeInHand ready opponent reaction
  let (ready, arsenalReaction) ← placeCard ready opponent .arsenal reaction
  let (ready, strikeId) ← placeInHand ready payer strike
  let defending ← beginAttack ready (.playCard strikeId)
  let armored ← runActions defending [⟨.player opponent, .defendCard armorId⟩]
  let reacting ← runActions armored
    (⟨.player opponent, .defendDone⟩ :: (passBoth ++ [⟨.player payer, .pass⟩]))
  let canBlock := decide (2 < initialPower)
  let canReact := decide (2 < initialPower + if piercing then 1 else 0)
  return (runActions defending [⟨.player opponent, .defendCard blockId⟩]).isSome == canBlock &&
    (runActions armored [⟨.player opponent, .defendCard blockId⟩]).isSome == canBlock &&
    (runActions reacting [⟨.player opponent, .playCard handReaction⟩]).isSome == canReact &&
    (runActions reacting [⟨.player opponent, .playCard arsenalReaction⟩]).isSome

#guard benjiDefenseScenario 2 false == some true
#guard benjiDefenseScenario 2 true == some true
#guard benjiDefenseScenario 3 false == some true

private def benjiReactionRecheck : Option Bool := do
  let hero := FabCards.CRU.CRU_047
  let strike : CardDef :=
    { id := ⟨"benji-recheck-attack"⟩
      front := {
        name := "Test attack", types := [.action], subtypes := [.attack], power := some 2
        cost := some { actionPoints := 1 } } }
  let block : CardDef :=
    { id := ⟨"benji-recheck-block"⟩
      front := { name := "Test defense reaction", types := [.defenseReaction], defense := some 3
                 cost := some {} } }
  let changePower (name : String) (kind : CardType) (amount : Int) : CardDef :=
    { id := ⟨name⟩
      front := {
        name, types := [kind], cost := some {}
        playEffect := some { body := .grant (.obj .currentAttack) (.addPower (.const amount)) .thisChainLink } } }
  let boost := changePower "Test attack reaction" .attackReaction 1
  let reduction := changePower "Test attack reduction" .instant (-1)
  let (ready, _) ← placeCard (combatBoard [hero, strike, block, boost, reduction]) payer .hero hero
  let (ready, attackId) ← placeInHand ready payer strike
  let (ready, reactionId) ← placeInHand ready opponent block
  let (ready, boostId) ← placeInHand ready payer boost
  let (ready, reductionId) ← placeInHand ready payer reduction
  let defending ← beginAttack ready (.playCard attackId)
  let reacting ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let boosted ← runActions reacting
    ([⟨.player payer, .playCard boostId⟩] ++ passBoth ++ [⟨.player payer, .pass⟩])
  let announced ← runActions boosted [⟨.player opponent, .playCard reactionId⟩]
  let reduced ← runActions announced
    ([⟨.player opponent, .pass⟩, ⟨.player payer, .playCard reductionId⟩] ++ passBoth)
  let resolved ← runActions reduced passBoth
  let link ← resolved.combat.bind CombatChain.activeLink?
  return activeAttackPower? boosted == some 3 && activeAttackPower? reduced == some 2 &&
    announced.zone .stack != [] && link.defending.isEmpty &&
    (resolved.zone (.player opponent .graveyard)).any
      (fun id => (resolved.cardDefOf? id).any (·.id == block.id))

#guard benjiReactionRecheck == some true

-- A single defender must exceed the weapon attack's live power when the state trigger fires.
private def delayedWeaponBreakScenario (firstDefense secondDefense : Int)
    (beforeDefense response : Int) (breaks : Bool) : Option Bool := do
  let weapon := FabCards.CRU.CRU_051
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
  let defending ← beginAttack (boost ready 1 beforeDefense) (.attackWeapon weaponId)
  let blocked ← runActions defending [⟨.player opponent, .defendCard firstId⟩,
    ⟨.player opponent, .defendCard secondId⟩]
  let link ← blocked.combat.bind CombatChain.activeLink?
  let staged ← runActions blocked [⟨.player opponent, .defendDone⟩]
  let answered := boost staged 2 response
  let armed ← if breaks then resolveOnlyTrigger answered else some answered
  let current ← armed.combat.bind CombatChain.activeLink?
  let resolved ← runActions armed (passBoth ++ passBoth ++ passBoth)
  let closing ← runActions resolved passBoth
  let closed ← if breaks then do
    let [trigger] ← some closing.pendingTriggers | none
    runActions closing [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
    else some closing
  return staged.pendingTriggers.length == (if breaks then 1 else 0) &&
    armed.delayedTriggers.length == (if breaks then 1 else 0) &&
    armed.locate weaponId == some .combatChain && (armed.poolOf payer).resources == 0 &&
    linkTotalDefense blocked link == (firstDefense + secondDefense).toNat &&
    linkAttackPower armed current == (2 + beforeDefense + response).toNat &&
    linkHasKeyword armed current .goAgain && (resolved.poolOf payer).actionPoints == 2 &&
    (closed.zone (.player payer .weapon)).isEmpty == breaks &&
    (closed.zone (.player payer .graveyard)).any (fun id =>
      (closed.cardDefOf? id).any (·.id == weapon.id)) == breaks &&
    closed.delayedTriggers.isEmpty && closed.combat.isNone

#guard delayedWeaponBreakScenario 3 0 0 0 true == some true
#guard delayedWeaponBreakScenario 2 2 0 0 false == some true
#guard delayedWeaponBreakScenario 3 2 1 0 false == some true
#guard delayedWeaponBreakScenario 3 0 0 2 true == some true

-- A qualifying hit can grant Go Again to both the current Combo attack and later ones.
private def comboEquipmentScenario (ninja combo hit accept : Bool) : Option Bool := do
  let boots := FabCards.CRU.CRU_053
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
  let qualified := ninja && hit
  let chose ← if qualified then do
    let deciding ← resolveOnlyTrigger damaged
    runActions deciding [⟨.player payer, .pickMay accept⟩]
    else some damaged
  let finished ← runActions chose passBoth
  let currentLink ← finished.combat.bind CombatChain.activeLink?
  let following ← beginAttack finished (.playCard nextId)
  let followingPlain ← beginAttack finished (.playCard plainId)
  let nextLink ← following.combat.bind CombatChain.activeLink?
  let plainLink ← followingPlain.combat.bind CombatChain.activeLink?
  let expired := following.expireEffects .thisTurn
  let spent := qualified && accept
  return damaged.pendingTriggers.length == (if qualified then 1 else 0) &&
    objEffectiveDefense worn wornId == some 0 && (worn.zone (.player payer .legs)).contains wornId &&
    (chose.zone (.player payer .legs)).isEmpty == spent && currentLink.hit == hit &&
    linkHasKeyword finished currentLink .goAgain == (spent && combo) &&
    (finished.poolOf payer).actionPoints == (if spent && combo then 2 else 1) &&
    linkHasKeyword following nextLink .goAgain == spent &&
    !linkHasKeyword followingPlain plainLink .goAgain &&
    !linkHasKeyword expired nextLink .goAgain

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
private def costRestrictedComboScenario (correctOpener hits : Bool) : Option Bool := do
  let balance := CounterKind.named "balance"
  let aura := FabCards.CRU.CRU_075
  let opener : CardDef :=
    { id := ⟨"simulation-cost-combo-opener"⟩
      front := { name := if correctOpener then "Crane Dance" else "Test unrelated opener"
                 types := [.action], subtypes := [.attack], power := some 1
                 cost := some { actionPoints := 1 }, keywords := [.goAgain] } }
  let strike := FabCards.CRU.CRU_054_B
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
  let actions := legalActions defending
  let low := actions.contains ⟨.player opponent, .defendCard cheapId⟩
  let same := actions.contains ⟨.player opponent, .defendCard equalId⟩
  let noCost := actions.contains ⟨.player opponent, .defendCard armorId⟩
  let damageBoard ← if hits then some defending else
    runActions defending [⟨.player opponent, .defendCard equalId⟩]
  let damaged ← runActions damageBoard finish
  let checked := !prior.hit && link.linkId.n == 2 &&
    low == !correctOpener && same && noCost
  let zone := Zone.player payer .permanent
  if !correctOpener || !hits then
    return checked && damaged.pendingTriggers.isEmpty && (damaged.zone zone).isEmpty
  else
    let summoned ← resolveOnlyTrigger damaged
    let token ← (summoned.zone zone).head?
    let damage (state : GameState) (kind : DamageKind) (amount : Nat) :=
      (applyDamageWithPrevention state payer kind amount).1
    let reduced := damage (damage summoned .physical 3) .arcane 2
    let unstoppable := (applyDamageWithPrevention summoned payer .physical 3 (preventable := false)).1
    let otherPhase ← beginActionPhase (closeCombatChainStep reduced).1 opponent 4
    let firstPhase ← beginActionPhase otherPhase payer 5
    let depleted ← resolveOnlyTrigger firstPhase
    let underProtection := damage depleted .generic 2
    let secondPhase ← beginActionPhase underProtection payer 7
    let removed ← resolveOnlyTrigger secondPhase
    let unprotected := damage removed .physical 2
    return checked && (summoned.zone zone) == [token] &&
      (summoned.cardDefOf? token).any (·.id == aura.id) &&
      reduced.lifeOf payer == 37 && unstoppable.lifeOf payer == 37 && otherPhase.pendingTriggers.isEmpty &&
      (otherPhase.obj? token).any (fun obj => obj.counterCount balance == 1) &&
      (depleted.obj? token).any (fun obj => obj.counterCount balance == 0) &&
      underProtection.lifeOf payer == 36 && (removed.zone zone).isEmpty &&
      unprotected.lifeOf payer == 34

#guard costRestrictedComboScenario true true == some true
#guard costRestrictedComboScenario true false == some true
#guard costRestrictedComboScenario false true == some true

end FabTest.CruNinjaSimulations
