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

end FabTest.CruWarriorSimulations
