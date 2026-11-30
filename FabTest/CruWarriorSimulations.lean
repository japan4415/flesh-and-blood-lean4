module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Crucible of War Warrior rule simulations -/

namespace FabTest.CruWarriorSimulations

open Fab FabTest.CruSimulationFixtures

private def combatBoard (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer
    { actionPoints := 1, resources := 4 }

private def weapon (id : String) (subtype : Subtype) (once : Bool := false)
    (goAgain : Bool := true) : CardDef :=
  { id := ⟨id⟩
    front := { name := "Test weapon", types := [.weapon], subtypes := [subtype, .oneHanded]
               power := some 2, keywords := if goAgain then [.goAgain] else []
               abilities := [.activated .action once { actionPoints := 1, resources := 1 }
                 [] none false { body := .prim .weaponAttack }] } }

private def announceAttack (state : GameState) (kind : ActionKind) : Option GameState :=
  runActions state (⟨.player payer, kind⟩ :: (passBoth ++ passBoth))

private def finishAttack (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))

private structure WeaponUse where
  source : ObjId
  isSword : Bool
  hit : Bool

private def weaponUse (state : GameState) : Option WeaponUse := do
  let link ← state.combat.bind CombatChain.activeLink?
  let source ← link.attackSource
  let chars ← state.characteristics source
  if link.attacker == payer && chars.types.contains .weapon then
    some ⟨source, chars.subtypes.contains .sword, link.hit⟩
  else none

-- CRU077 uses a sword-only activation ordinal but all weapon attacks for the
-- end-phase threshold, with token count based on the subset that hit (CR 4.4, 5.2, 7.5).
private def secondSwordCost (uses : List WeaponUse) (card : CardDef) : AssetCost :=
  let cost := weaponAttackCost card
  if card.front.subtypes.contains .sword && uses.countP (·.isSword) == 1 then
    { cost with resources := cost.resources - 1 }
  else cost

private def rewardWeaponHits (state : GameState) (uses : List WeaponUse) (token : CardId) :
    GameState :=
  if state.phase == .endPhase && state.active == some payer && uses.length >= 2 then
    (execPrim state payer ⟨0⟩ [] (.createToken .controller token (uses.countP (·.hit)))).1
  else state

private def secondSwordScenario (secondHit : Bool) : Option Bool := do
  let sword := weapon "simulation-swords-used" .sword
  let dagger := weapon "simulation-other-weapon-used" .dagger
  let attack : CardDef :=
    { id := ⟨"simulation-weapon-count-normal-attack"⟩
      front := { name := "Test normal strike", types := [.action], subtypes := [.attack]
                 power := some 2, cost := some { actionPoints := 1 }, keywords := [.goAgain] } }
  let reward : CardDef :=
    { id := ⟨"simulation-weapon-hit-item"⟩
      front := { name := "Test item token", types := [.token], subtypes := [.item] } }
  let (equipped, swordId) ← placeCard (combatBoard [sword, dagger, attack, reward]) payer .weapon sword
  let (withDagger, daggerId) ← placeCard equipped payer .weapon dagger
  let (ready, attackId) ← placeInHand withDagger payer attack
  let first ← announceAttack ready (.attackWeapon swordId) >>= finishAttack
  let firstUse ← weaponUse first
  let intervening ← announceAttack first (.playCard attackId) >>= finishAttack
  let shielded := if secondHit then intervening else
    (execPrim intervening opponent swordId [] (.preventDamageOnce .controller (.const 2))).1
  let second ← announceAttack shielded (.attackWeapon swordId) >>= finishAttack
  let secondUse ← weaponUse second
  let third ← announceAttack second (.attackWeapon daggerId) >>= finishAttack
  let thirdUse ← weaponUse third
  let zone := Zone.player payer .permanent
  let ended := beginEndPhase third payer []
  let beforeEnd := rewardWeaponHits third [firstUse, secondUse, thirdUse] reward.id
  let single := rewardWeaponHits ended [firstUse] reward.id
  let repeated := rewardWeaponHits ended [firstUse, secondUse] reward.id
  let allWeapons := rewardWeaponHits ended [firstUse, secondUse, thirdUse] reward.id
  let noResources := ready.setPool payer { actionPoints := 1 }
  let eligible := spendAssetCost noResources payer (secondSwordCost [firstUse, thirdUse] sword)
  return firstUse.source == swordId && secondUse.source == swordId && thirdUse.source == daggerId &&
    firstUse.hit && secondUse.hit == secondHit && thirdUse.hit && (weaponUse intervening).isNone &&
    (secondSwordCost [] sword).resources == 1 &&
    (secondSwordCost [thirdUse] sword).resources == 1 &&
    (secondSwordCost [firstUse] dagger).resources == 1 &&
    (secondSwordCost [secondUse, firstUse] sword).resources == 1 &&
    (spendAssetCost noResources payer (secondSwordCost [] sword)).isNone &&
    eligible.any (fun state => state.poolOf payer == {}) &&
    (beforeEnd.zone zone).isEmpty && (single.zone zone).isEmpty &&
    (repeated.zone zone).length == (if secondHit then 2 else 1) &&
    (allWeapons.zone zone).length == (if secondHit then 3 else 2) &&
    (allWeapons.zone zone).all (fun id => (allWeapons.cardDefOf? id).any (·.id == reward.id))

#guard secondSwordScenario true == some true
#guard secondSwordScenario false == some true

-- CRU079 and CRU080 count one or more attack-action defenders for a single
-- bonus on the defended weapon through turn end (CR 6.2, 6.6, 7.3).
private def applyDefendedWeaponBonus (state : GameState) (link : ChainLink) : GameState :=
  let qualifying := link.defending.any fun id =>
    (state.characteristics id).any fun chars =>
      chars.types.contains .action && chars.subtypes.contains .attack
  if !qualifying then state else
    match link.attackSource with
    | none => state
    | some source =>
      applyChainLinkMod state payer source [] .self_ (.addPower (.const 1)) .thisTurn

private def defendedWeaponScenario (firstAttack secondAttack : Bool) : Option Bool := do
  let sword := weapon "simulation-defended-weapon" .sword true false
  let defender (name : String) (isAttack : Bool) : CardDef :=
    { id := ⟨name⟩
      front := { name, types := [.action], subtypes := if isAttack then [.attack] else []
                 defense := some 1 } }
  let first := defender "Test first defender" firstAttack
  let second := defender "Test second defender" secondAttack
  let (equipped, swordId) ← placeCard (combatBoard [sword, first, second]) payer .weapon sword
  let (withOtherSword, otherId) ← placeCard equipped payer .weapon sword
  let (holding, firstId) ← placeInHand withOtherSword opponent first
  let (ready, secondId) ← placeInHand holding opponent second
  let defending ← announceAttack ready (.attackWeapon swordId)
  let declared ← runActions defending
    [⟨.player opponent, .defendCard firstId⟩, ⟨.player opponent, .defendCard secondId⟩]
  let link ← declared.combat.bind CombatChain.activeLink?
  let buffed := applyDefendedWeaponBonus declared link
  let resolved ← finishAttack buffed
  let after ← resolved.combat.bind CombatChain.activeLink?
  let closed := (closeCombatChainStep resolved).1
  let returned ← (closed.zone (.player payer .weapon)).find? (· != otherId)
  let expires := closed.expireEffects .thisTurn
  let bonus := if firstAttack || secondAttack then 1 else 0
  return linkAttackPower declared link == 2 &&
    linkAttackPower resolved after == 2 + bonus && after.damageDealt == bonus &&
    objEffectivePower closed returned == some (2 + Int.ofNat bonus) &&
    objEffectivePower closed otherId == some 2 && objEffectivePower expires returned == some 2

#guard defendedWeaponScenario true true == some true
#guard defendedWeaponScenario true false == some true
#guard defendedWeaponScenario false false == some true

-- CRU081 motivates paying for an activation with its source and scoping a
-- discount to all sword activations this turn, with Temper as an independent path
-- (CR 5.2, 6.2, 8.3.5, 8.3.10).
private def swordEquipmentDiscount (card : CardDef) (created current : Nat) : AssetCost :=
  let normal := weaponAttackCost card
  if created == current && card.front.subtypes.contains .sword then
    { normal with resources := normal.resources - 1 }
  else normal

private def swordEquipmentScenario : Option Bool := do
  let armor : CardDef :=
    { id := ⟨"simulation-sword-discount-armor"⟩
      front := { name := "Test sword armor", types := [.equipment], subtypes := [.chest]
                 defense := some 2, keywords := [.temper]
                 abilities := [.activated .action false { actionPoints := 1 }
                   [{ cost := .destroySelf }] none true { body := .nop }] } }
  let first := weapon "simulation-discounted-sword-one" .sword
  let second := weapon "simulation-discounted-sword-two" .sword
  let dagger := weapon "simulation-not-discounted-dagger" .dagger
  let initial := (combatBoard [armor, first, second, dagger]).setPool payer { actionPoints := 1 }
  let (ready, source) ← placeCard initial payer .chest armor
  let (onChain, defended) ← moveObj ready source .combatChain .top false
  let worn := (applyEquipmentWear onChain defended).1
  let (again, defendedAgain) ← moveObj worn defended .combatChain .top false
  let broken := (applyEquipmentWear again defendedAgain).1
  let paid ← runActions ready [⟨.player payer, .activateAbility source 0 none⟩]
  let settled ← runActions paid passBoth
  let cost (card : CardDef) := swordEquipmentDiscount card settled.turn settled.turn
  let firstPayment ← spendAssetCost settled payer (cost first)
  let withActionPoint := firstPayment.setPool payer { actionPoints := 1 }
  let secondPayment ← spendAssetCost withActionPoint payer (cost second)
  let expired := swordEquipmentDiscount second settled.turn (settled.turn + 1)
  let destroyed (state : GameState) := (state.zone (.player payer .graveyard)).any fun id =>
    (state.cardDefOf? id).any (·.id == armor.id)
  return objEffectiveDefense worn defended == some 1 && destroyed broken &&
    destroyed paid && destroyed settled && (paid.poolOf payer).actionPoints == 0 &&
    (settled.poolOf payer).actionPoints == 1 && secondPayment.poolOf payer == {} &&
    (spendAssetCost settled payer (cost dagger)).isNone &&
    (spendAssetCost settled payer expired).isNone

#guard swordEquipmentScenario == some true

private def startReaction (state : GameState) (defenders : List ObjId := []) : Option GameState :=
  runActions state ((defenders.map fun id => ⟨.player opponent, .defendCard id⟩) ++
    (⟨.player opponent, .defendDone⟩ :: passBoth))

-- CRU082 grants one extra activation to the selected sword, with ordinary
-- timing and payment still required (CR 5.1, 5.2, 7.4, 8.3.1).
private def extraSwordAttackScenario : Option Bool := do
  let reaction : CardDef :=
    { id := ⟨"simulation-extra-sword-reaction"⟩
      front := { name := "Test extra sword attack", types := [.attackReaction]
                 playEffect := some
                   { targets := [{ kind := .anyWeapon, filter := { subtypes := [.sword] } }]
                     body := .grant (.obj (.slot 0)) .additionalWeaponAttack .thisTurn } } }
  let sword := weapon "simulation-repeatable-by-effect-sword" .sword true false
  let dagger := weapon "simulation-dagger-rejected-by-reaction" .dagger true false
  let funded := (combatBoard [reaction, sword, dagger]).setPool payer
    { actionPoints := 2, resources := 4 }
  let (equipped, swordId) ← placeCard funded payer .weapon sword
  let (twoWeapons, daggerId) ← placeCard equipped payer .weapon dagger
  let (ready, id) ← placeInHand twoWeapons payer reaction
  let defending ← announceAttack ready (.attackWeapon swordId)
  let reacting ← startReaction defending
  let choices ← runActions reacting [⟨.player payer, .playCard id⟩]
  let choose (id : ObjId) : Action := ⟨.player payer, .pickWeaponTarget id⟩
  let granted ← runActions choices (choose swordId :: passBoth)
  let afterFirst ← runActions granted (passBoth ++ passBoth)
  let second ← announceAttack afterFirst (.attackWeapon swordId) >>= finishAttack
  let freshPoints := second.setPool payer { actionPoints := 1, resources := 2 }
  let swing : Action := ⟨.player payer, .attackWeapon swordId⟩
  let exhausted := afterFirst.setPool payer { actionPoints := 0, resources := 2 }
  let expired := afterFirst.expireEffects .thisTurn
  return (legalActions choices).contains (choose swordId) &&
    !((legalActions choices).contains (choose daggerId)) &&
    (legalActions afterFirst).contains swing && (afterFirst.poolOf payer).actionPoints == 1 &&
    !(canAttackWithWeapon exhausted payer swordId) && !(canAttackWithWeapon expired payer swordId) &&
    !(canAttackWithWeapon freshPoints payer swordId) && (second.poolOf payer).resources == 2 &&
    (second.combat.bind CombatChain.activeLink?).any (·.turnAttackOrdinal == 2)

#guard extraSwordAttackScenario == some true

-- CRU083 combines a weapon-attack target with a private optional banish and
-- play permission lasting until chain close (CR 5.1, 7.4, 7.7, 8.3.8).
private def banishRepriseReaction (state : GameState) (source : ObjId) (accept : Bool) :
    GameState × Option ObjId :=
  if !evalCondition state payer source false .defendedFromHandThisLink then (state, none) else
    let deck := Zone.player payer .deck
    match (state.zone deck).head? with
    | some top =>
      if accept && (state.cardDefOf? top).any (·.front.hasType .attackReaction) then
        match moveObj state top (.player payer .banished) .top false with
        | some (moved, id) =>
          let effect : ContinuousEffect :=
            { id := moved.nextTimestamp, source, controller := payer, target := .obj id
              op := .allowBanishedPlay none, duration := .thisCombatChain
              timestamp := ⟨moved.nextTimestamp⟩ }
          ({ moved with activeEffects := moved.activeEffects ++ [effect]
                        nextTimestamp := moved.nextTimestamp + 1 }, some id)
        | none => (state, none)
      else (state, none)
    | none => (state, none)

private def repriseWeaponScenario (handDefense reactionOnTop accept : Bool) : Option Bool := do
  let buff : EffectDef :=
    { targets := [{ kind := .weaponAttack }]
      body := .grant (.obj (.slot 0)) (.addPower (.const 3)) .thisChainLink }
  let reaction : CardDef :=
    { id := ⟨"simulation-reprise-weapon-reaction"⟩
      front := { name := "Test weapon reaction", types := [.attackReaction]
                 cost := some { resources := 2 }
                 playEffect := some buff } }
  let candidate : CardDef :=
    { id := ⟨"simulation-reprise-top-card"⟩
      front := { name := "Test deck card"
                 types := if reactionOnTop then [.attackReaction] else [.action] } }
  let shield : CardDef :=
    { id := ⟨"simulation-reprise-shield"⟩
      front := { name := "Test defending card", defense := some 1
                 types := if handDefense then [.action] else [.equipment] } }
  let sword := weapon "simulation-reprise-sword" .sword
  let initial := combatBoard [reaction, candidate, shield, sword]
  let (armed, weaponId) ← placeCard initial payer .weapon sword
  let (withReaction, id) ← placeInHand armed payer reaction
  let (withTop, top) ← placeCard withReaction payer .deck candidate
  let (ready, defenderId) ←
    placeCard withTop opponent (if handDefense then .hand else .head) shield
  let defending ← announceAttack ready (.attackWeapon weaponId)
  let reacting ← startReaction defending [defenderId]
  let resolved ← runActions reacting (⟨.player payer, .playCard id⟩ :: passBoth)
  let link ← resolved.combat.bind CombatChain.activeLink?
  let (prepared, banished) := banishRepriseReaction resolved id accept
  let checked := linkAttackPower resolved link == 5 && (resolved.poolOf payer).resources == 1
  let shouldBanish := handDefense && reactionOnTop && accept
  if !shouldBanish then
    return checked && banished.isNone && prepared.zone (.player payer .deck) == [top]
  else
    let banished ← banished
    let currentId ← link.attack
    let expired := (closeCombatChainStep prepared).1
    let resumed ← runActions prepared (passBoth ++ passBoth)
    let later ← announceAttack resumed (.attackWeapon weaponId)
    let laterLink ← later.combat.bind CombatChain.activeLink?
    let laterReaction ← startReaction later
    let play : Action := ⟨.player payer, .playCard banished⟩
    return checked && (prepared.zone (.player payer .deck)).isEmpty &&
      !(canPlayFromBanished prepared payer banished true) &&
      (legalActions prepared).contains play && laterLink.attack != some currentId &&
      (legalActions laterReaction).contains play && !(canPlayFromBanished expired payer banished) &&
      expired.zone (.player payer .banished) == [banished]

#guard repriseWeaponScenario true true true == some true
#guard repriseWeaponScenario true true false == some true
#guard repriseWeaponScenario true false true == some true
#guard repriseWeaponScenario false true true == some true

-- CRU084 consumes the weapon-only combat grant once and independently rewards
-- every qualifying hit during the turn (CR 6.2, 6.6, 7.5, 7.6.2).
private def mintPerWeaponHit (state : GameState) (turn : Nat) (token : CardId) : GameState :=
  if state.turn == turn && (weaponUse state).any (·.hit) then
    (execPrim state payer ⟨0⟩ [] (.createToken .controller token 2)).1
  else state

private def nextWeaponAndHitTokensScenario (secondHits : Bool) : Option Bool := do
  let buff := Effect.seqL
    [.grant (.nextAttack .weaponAttack) (.addPower (.const 2)) .thisTurn,
     .grant (.nextAttack .weaponAttack) (.grantKeyword .goAgain) .thisTurn]
  let setup : CardDef :=
    { id := ⟨"simulation-next-weapon-setup"⟩
      front := { name := "Test weapon setup", types := [.action]
                 cost := some { actionPoints := 1, resources := 1 }, keywords := [.goAgain]
                 playEffect := some { body := buff } } }
  let normal : CardDef :=
    { id := ⟨"simulation-unqualified-attack"⟩
      front := { name := "Test non-weapon attack", types := [.action], subtypes := [.attack]
                 power := some 2, cost := some { actionPoints := 1 }, keywords := [.goAgain] } }
  let token : CardDef :=
    { id := ⟨"simulation-weapon-hit-reward-item"⟩
      front := { name := "Test item", types := [.token], subtypes := [.item] } }
  let sword := weapon "simulation-weapon-hit-reward-sword" .sword false false
  let (equipped, weaponId) ← placeCard (combatBoard [setup, normal, token, sword]) payer .weapon sword
  let (holding, id) ← placeInHand equipped payer setup
  let (ready, normalId) ← placeInHand holding payer normal
  let buffed ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let normalHit ← announceAttack buffed (.playCard normalId) >>= finishAttack
  let normalAward := mintPerWeaponHit normalHit buffed.turn token.id
  let first ← announceAttack normalAward (.attackWeapon weaponId) >>= finishAttack
  let firstLink ← first.combat.bind CombatChain.activeLink?
  let awarded := mintPerWeaponHit first buffed.turn token.id
  let shielded := if secondHits then awarded else
    (execPrim awarded opponent weaponId [] (.preventDamageOnce .controller (.const 2))).1
  let second ← announceAttack shielded (.attackWeapon weaponId) >>= finishAttack
  let secondLink ← second.combat.bind CombatChain.activeLink?
  let final := mintPerWeaponHit second buffed.turn token.id
  let anotherTurn := mintPerWeaponHit { first with turn := first.turn + 1 } buffed.turn token.id
  let zone := Zone.player payer .permanent
  return (normalAward.zone zone).isEmpty && normalAward.activeEffects.length == 2 &&
    firstLink.damageDealt == 4 && linkHasKeyword first firstLink .goAgain &&
    (awarded.zone zone).length == 2 && first.activeEffects.isEmpty &&
    linkAttackPower second secondLink == 2 && !linkHasKeyword second secondLink .goAgain &&
    secondLink.hit == secondHits && (final.zone zone).length == (if secondHits then 4 else 2) &&
    (anotherTurn.zone zone).isEmpty

#guard nextWeaponAndHitTokensScenario true == some true
#guard nextWeaponAndHitTokensScenario false == some true

private def ordinaryAttack (id : String) : CardDef :=
  { id := ⟨id⟩
    front := { name := "Test normal attack", types := [.action], subtypes := [.attack]
               power := some 3, cost := some { actionPoints := 1 }, keywords := [.goAgain] } }

-- CRU085–CRU087 keep the weapon bonus and the defender's first successful
-- defense-reaction payment as independent effects (CR 5.1.7, 6.2, 7.4).
private def payReactionTax (state : GameState) (player : PlayerId) (card : CardDef)
    (taxTurn : Option Nat) (reduction : Nat := 0) : Option (GameState × Option Nat) := do
  let base := cardPlayCost card
  let taxed := taxTurn == some state.turn && card.front.hasType .defenseReaction &&
    (state.combat.bind CombatChain.activeLink?).any (·.defender == player)
  let paid ← spendAssetCost state player
    { base with resources := (base.resources + (if taxed then 1 else 0)) - reduction }
  return (paid, if taxed then none else taxTurn)

private def nextWeaponTaxScenario (bonus : Int) : Option Bool := do
  let buff := Effect.grant (.nextAttack .weaponAttack) (.addPower (.const bonus)) .thisTurn
  let setup : CardDef :=
    { id := ⟨"simulation-weapon-bonus-with-tax"⟩
      front := { name := "Test weapon setup", types := [.action], keywords := [.goAgain]
                 cost := some { actionPoints := 1, resources := 1 }
                 playEffect := some { body := buff } } }
  let defense : CardDef :=
    { id := ⟨"simulation-paid-defense-reaction"⟩
      front := { name := "Test defense reaction", types := [.defenseReaction]
                 cost := some { resources := 1 } } }
  let instant : CardDef :=
    { id := ⟨"simulation-instant-ignores-tax"⟩
      front := { name := "Test instant", types := [.instant], cost := some { resources := 1 } } }
  let strike := ordinaryAttack "simulation-nonweapon-keeps-bonus"
  let sword := weapon "simulation-tax-case-sword" .sword
  let (armed, weaponId) ← placeCard (combatBoard [setup, defense, instant, strike, sword])
    payer .weapon sword
  let (withSetup, setupId) ← placeInHand armed payer setup
  let (ready, strikeId) ← placeInHand withSetup payer strike
  let buffed ← runActions ready (⟨.player payer, .playCard setupId⟩ :: passBoth)
  let tax := some buffed.turn
  let first ← announceAttack buffed (.playCard strikeId)
  let reacting ← startReaction first
  let onlyOne := reacting.setPool opponent { resources := 1 }
  let funded := reacting.setPool opponent { resources := 4 }
  let (paidInstant, stillPending) ← payReactionTax funded opponent instant tax
  let (paidTax, consumed) ← payReactionTax paidInstant opponent defense stillPending
  let (paidSecond, _) ← payReactionTax paidTax opponent defense consumed
  let (discounted, _) ← payReactionTax onlyOne opponent defense tax 1
  let (withoutTax, _) ← payReactionTax { onlyOne with turn := onlyOne.turn + 1 } opponent defense tax
  let firstResolved ← finishAttack first
  let swordAttack ← announceAttack firstResolved (.attackWeapon weaponId) >>= finishAttack
  let followingSword ← announceAttack swordAttack (.attackWeapon weaponId) >>= finishAttack
  let power (state : GameState) := (state.combat.bind CombatChain.activeLink?).map (linkAttackPower state)
  return (payReactionTax onlyOne opponent defense tax).isNone && stillPending == tax &&
    consumed.isNone && ([paidInstant, paidTax, paidSecond, discounted, withoutTax].map
      (fun state => (state.poolOf opponent).resources)) == [3, 1, 0, 0, 0] &&
    power firstResolved == some 3 && power swordAttack == some (2 + bonus).toNat &&
    power followingSword == some 2

#guard nextWeaponTaxScenario 3 == some true
#guard nextWeaponTaxScenario 2 == some true
#guard nextWeaponTaxScenario 1 == some true

-- CRU088–CRU090 recheck Reprise on resolution, then grant power to the next
-- attack of any kind (CR 5.1, 6.2, 7.4, 8.3.8).
private def repriseNextAttackScenario (bonus : Int) (handDefense lateDefense : Bool) :
    Option Bool := do
  let effect : EffectDef :=
    { targets := [{ kind := .weaponAttack }]
      body := .seqL [.grant (.obj (.slot 0)) (.addPower (.const bonus)) .thisChainLink,
        .ifThen .defendedFromHandThisLink
          (.grant (.nextAttack .any) (.addPower (.const 1)) .thisTurn) .nop] }
  let reaction : CardDef :=
    { id := ⟨"simulation-reprise-weapon-and-next-attack"⟩
      front := { name := "Test attack reaction", types := [.attackReaction]
                 cost := some { resources := 1 }, playEffect := some effect } }
  let defender : CardDef :=
    { id := ⟨"simulation-reprise-first-defender"⟩
      front := { name := "Test defender", defense := some 1
                 types := if handDefense then [.action] else [.equipment] } }
  let defenseReaction : CardDef :=
    { id := ⟨"simulation-reprise-late-defense"⟩
      front := { name := "Test response from hand", types := [.defenseReaction], defense := some 1 } }
  let sword := weapon "simulation-reprise-next-sword" .sword
  let next := ordinaryAttack "simulation-reprise-next-normal-attack"
  let (withSword, swordId) ← placeCard (combatBoard [reaction, defender, defenseReaction, sword, next])
    payer .weapon sword
  let (withReaction, reactionId) ← placeInHand withSword payer reaction
  let (holding, nextId) ← placeInHand withReaction payer next
  let (equipped, blockId) ← placeCard holding opponent (if handDefense then .hand else .head) defender
  let (ready, lateId) ← placeInHand equipped opponent defenseReaction
  let defending ← announceAttack ready (.attackWeapon swordId)
  let reacting ← startReaction defending [blockId]
  let onStack ← runActions reacting [⟨.player payer, .playCard reactionId⟩]
  let respond : List Action := [⟨.player payer, .pass⟩, ⟨.player opponent, .playCard lateId⟩]
  let resolved ← runActions onStack (if lateDefense then respond ++ passBoth.reverse ++ passBoth
    else passBoth)
  let current ← resolved.combat.bind CombatChain.activeLink?
  let completed ← runActions resolved (passBoth ++ passBoth)
  let following ← announceAttack completed (.playCard nextId) >>= finishAttack
  let followLink ← following.combat.bind CombatChain.activeLink?
  let swordFollowing ← announceAttack following (.attackWeapon swordId)
  let last ← swordFollowing.combat.bind CombatChain.activeLink?
  return linkAttackPower resolved current == (2 + bonus).toNat &&
    (current.defendedFromHandCount > 0) == (handDefense || lateDefense) &&
    linkAttackPower following followLink == (if handDefense || lateDefense then 4 else 3) &&
    linkAttackPower swordFollowing last == 2 && swordFollowing.activeEffects.isEmpty

#guard repriseNextAttackScenario 3 true false == some true
#guard repriseNextAttackScenario 2 true false == some true
#guard repriseNextAttackScenario 1 true false == some true
#guard repriseNextAttackScenario 3 false false == some true
#guard repriseNextAttackScenario 3 false true == some true

-- CRU091–CRU096 use distinct scopes for the next weapon attack and the
-- next attack of any kind, with the latter influenced by a prior weapon activation
-- even when that weapon attack missed (CR 6.2, 7.1, 7.5).
private def splitNextAttackScenario (push : Bool) (bonus : Int) (priorWeapon : Bool) :
    Option Bool := do
  let tax := if push then 1 else 0
  let weaponMod := if push then ContinuousMod.addPower (.const bonus)
    else .grantKeyword .goAgain
  let conditionalMod := if push then ContinuousMod.grantKeyword .dominate
    else .addPower (.const bonus)
  let setup : CardDef :=
    { id := ⟨"simulation-split-next-attack-setup"⟩
      front := { name := "Test split next attack setup", types := [.action], keywords := [.goAgain]
                 cost := some { actionPoints := 1, resources := tax }
                 playEffect := some { body := .grant (.nextAttack .weaponAttack) weaponMod .thisTurn } } }
  let sword := weapon "simulation-split-next-attack-sword" .sword false false
  let strike := ordinaryAttack "simulation-split-next-attack-plain"
  let (armed, swordId) ← placeCard (combatBoard [setup, sword, strike]) payer .weapon sword
  let (withSetup, setupId) ← placeInHand armed payer setup
  let (withPrior, priorId) ← placeInHand withSetup payer strike
  let (ready, strikeId) ← placeInHand withPrior payer strike
  let shielded := (execPrim ready opponent swordId [] (.preventDamageOnce .controller (.const 3))).1
  let firstReady := if priorWeapon then applyChainLinkMod shielded payer setupId []
    (.nextAttack .weaponAttack) (.grantKeyword .goAgain) .thisTurn else shielded
  let priorAction := if priorWeapon then ActionKind.attackWeapon swordId else .playCard priorId
  let prior ← announceAttack firstReady priorAction >>= finishAttack
  let history := weaponUse prior
  let closed := (closeCombatChainStep prior).1
  let returnedSword ← (closed.zone (.player payer .weapon)).head?
  let buffed ← runActions closed (⟨.player payer, .playCard setupId⟩ :: passBoth)
  let ready := if history.isSome then applyChainLinkMod buffed payer setupId []
    (.nextAttack .any) conditionalMod .thisTurn else buffed
  let normal ← announceAttack ready (.playCard strikeId) >>= finishAttack
  let firstLink ← normal.combat.bind CombatChain.activeLink?
  let swordAttack ← announceAttack normal (.attackWeapon returnedSword)
  let secondLink ← swordAttack.combat.bind CombatChain.activeLink?
  let weaponFirst ← announceAttack ready (.attackWeapon returnedSword)
  let both ← weaponFirst.combat.bind CombatChain.activeLink?
  let conditionalBonus := if !push && priorWeapon then bonus else 0
  let weaponBonus := if push then bonus else 0
  return history.isSome == priorWeapon && history.all (!·.hit) &&
    linkAttackPower normal firstLink == (3 + conditionalBonus).toNat &&
    linkHasKeyword normal firstLink .dominate == (push && priorWeapon) &&
    normal.activeEffects.length == 1 && swordAttack.activeEffects.isEmpty &&
    linkAttackPower swordAttack secondLink == (2 + weaponBonus).toNat &&
    linkHasKeyword swordAttack secondLink .goAgain == !push &&
    !linkHasKeyword swordAttack secondLink .dominate && weaponFirst.activeEffects.isEmpty &&
    linkAttackPower weaponFirst both == (2 + conditionalBonus + weaponBonus).toNat &&
    linkHasKeyword weaponFirst both .goAgain == !push &&
    linkHasKeyword weaponFirst both .dominate == (push && priorWeapon)

#guard splitNextAttackScenario false 3 true == some true
#guard splitNextAttackScenario false 2 true == some true
#guard splitNextAttackScenario false 1 true == some true
#guard splitNextAttackScenario false 3 false == some true
#guard splitNextAttackScenario true 3 true == some true
#guard splitNextAttackScenario true 2 true == some true
#guard splitNextAttackScenario true 1 true == some true
#guard splitNextAttackScenario true 3 false == some true

end FabTest.CruWarriorSimulations
