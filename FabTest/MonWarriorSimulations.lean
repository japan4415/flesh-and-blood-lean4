module

import FabTest.CruSimulationFixtures
import Fab.Rules.Advanced
import FabCards.MON
meta import FabTest.CruSimulationFixtures
meta import Fab.Rules.Advanced
meta import FabCards.MON

/-! # Monarch Light Warrior rule simulations -/

namespace FabTest.MonWarriorSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) (resources : Nat := 4) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def chargeCard (state : GameState) (id : ObjId) : Option GameState := do
  let (paid, _, _) ← chargeFromHand state payer id
  return { paid with chargedThisTurn := insertUnique payer paid.chargedThisTurn }

-- The test supplies the additional-cost choice at the declaration boundary.
-- The engine's ordinary payment frame then pays assets or rolls back the play.
private def announceWithCharge (state : GameState) (id : ObjId)
    (payment : Option ObjId) : Option GameState := do
  let (announced, _) ← applyFrame state (play id)
  let staged ← payment.elim (some announced) (chargeCard announced)
  ((advance 64 staged []).toOption).map Prod.fst

private def attackFixture (power : Int) (cost : Nat) : CardDef :=
  { id := ⟨"simulation-warrior-charge-attack"⟩
    front := { name := "Test warrior attack", types := [.action], subtypes := [.attack]
               supertypes := [.talent .light, .class_ .warrior], power := some power, defense := some 3
               cost := some { actionPoints := 1, resources := cost } } }

private def paymentCard (id : String) (light : Bool) : CardDef :=
  { id := ⟨id⟩
    front := { name := "Test soul payment", types := [.action], defense := some 1
               supertypes := if light then [.talent .light] else [.generic] } }

private def finishDamage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def finishHit (state : GameState) : Option GameState := do
  match state.pendingTriggers with
  | [] => some state
  | [trigger] => runActions state ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  | _ => none

private def hasCard (state : GameState) (zone : ZoneKind) (card : CardDef) : Bool :=
  (state.zone (.player payer zone)).any fun id => (state.cardDefOf? id).any (·.id == card.id)

private inductive ChargeReward where
  | none | again | power | draw | soul
deriving DecidableEq

private def chargedAttack (power : Int) (cost : Nat) (reward : ChargeReward) : CardDef :=
  let base := attackFixture power cost
  let onAttack := match reward with
    | .again => [.grant .self_ (.grantKeyword .goAgain) .thisChainLink]
    | .power => [.grant .self_ (.addPower (.const 3)) .thisChainLink]
    | _ => []
  let onHit : List Ability := match reward with
    | .draw => [.triggered .onHit false none (some .chargedThisTurn) { body := .prim (.draw .controller (.const 1)) }]
    | .soul => [.triggered .onHit false none (some .chargedThisTurn) { body := .prim (.moveCard .self_ .soul .top false) }]
    | _ => []
  { base with front := { base.front with
    abilities := onHit
    playEffect := some { body := .ifThen .chargedThisTurn (.seqL onAttack) .nop } } }

private inductive SoulHistory where
  | ordinaryMove | earlierCharge | paysThisAttack | untouched
deriving DecidableEq

private def chargeScenario (power : Int) (cost : Nat) (reward : ChargeReward)
    (history : SoulHistory) (hit : Bool := true) : Option Bool := do
  let attack := chargedAttack power cost reward
  let marker := paymentCard "simulation-charge-payment" false
  let drawn := paymentCard "simulation-bolt-reward" true
  let (withAttack, id) ← placeInHand (table [attack, marker, drawn]) payer attack
  let (withPayment, payId) ← placeInHand withAttack payer marker
  let (withDeck, _) ← placeCard withPayment payer .deck drawn
  let ready ← match history with
    | .ordinaryMove => (putIntoSoul withDeck payer payId).map Prod.fst
    | .earlierCharge => chargeCard withDeck payId
    | _ => some withDeck
  let paid ← announceWithCharge ready id (if history == .paysThisAttack then some payId else none)
  let defending ← runActions paid (passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let attackId ← link.attack
  let charged := history == .earlierCharge || history == .paysThisAttack
  let expectedPower := power + if charged && reward == .power then 3 else 0
  let covered := if hit then defending else
    (execPrim defending opponent attackId [] (.preventDamageOnce .controller (.const expectedPower))).1
  let damaged ← finishDamage covered
  let resolved ← finishHit damaged
  let finished ← runActions resolved passBoth
  let soulGain := hit && charged && reward == .soul
  let expectedDraw := hit && charged && reward == .draw
  return paid.chargedThisTurn.contains payer == charged &&
    !paid.chargedThisTurn.contains opponent &&
    (paid.poolOf payer).resources == 4 - cost && (paid.poolOf payer).actionPoints == 0 &&
    hasCard paid .soul marker == (history != .untouched) &&
    hasCard paid .hand marker == (history == .untouched) &&
    linkAttackPower defending link == expectedPower.toNat &&
    damaged.lifeOf opponent == (if hit then 20 - expectedPower else 20) &&
    damaged.pendingTriggers.length == (if soulGain || expectedDraw then 1 else 0) &&
    hasCard finished .soul attack == soulGain && hasCard finished .hand drawn == expectedDraw &&
    (finished.poolOf payer).actionPoints == (if charged && reward == .again then 1 else 0)

-- MON036–MON038 use the controller's Charge history for Go Again.
#guard chargeScenario 5 1 .again .earlierCharge == some true
#guard chargeScenario 4 1 .again .ordinaryMove == some true
#guard chargeScenario 3 1 .again .untouched == some true

-- MON039–MON041 use the controller's Charge history for power.
#guard chargeScenario 4 1 .power .earlierCharge == some true
#guard chargeScenario 3 1 .power .ordinaryMove == some true
#guard chargeScenario 2 1 .power .earlierCharge == some true

-- MON042–MON044 optionally Charge at payment; drawing still requires a hit.
#guard chargeScenario 3 0 .draw .paysThisAttack == some true
#guard chargeScenario 2 0 .draw .earlierCharge false == some true
#guard chargeScenario 1 0 .draw .earlierCharge == some true
#guard chargeScenario 1 0 .draw .ordinaryMove == some true

-- MON045–MON047 and MON051–MON053 contribute to Charge history without a reward.
#guard chargeScenario 5 1 .none .paysThisAttack == some true
#guard chargeScenario 4 1 .none .untouched == some true
#guard chargeScenario 3 1 .none .paysThisAttack == some true
#guard chargeScenario 4 0 .none .paysThisAttack == some true
#guard chargeScenario 3 0 .none .untouched == some true
#guard chargeScenario 2 0 .none .paysThisAttack == some true

-- MON048–MON050 put the attack into Soul after a charged hit.
#guard chargeScenario 3 0 .soul .paysThisAttack == some true
#guard chargeScenario 2 0 .soul .earlierCharge == some true
#guard chargeScenario 1 0 .soul .paysThisAttack false == some true
#guard chargeScenario 1 0 .soul .ordinaryMove == some true

-- MON054–MON056 accept either their own or a previous Charge for Go Again.
#guard chargeScenario 4 1 .again .paysThisAttack == some true
#guard chargeScenario 3 1 .again .earlierCharge == some true
#guard chargeScenario 2 1 .again .untouched == some true

private def chargeRollbackScenario : Option Bool := do
  let attack := chargedAttack 4 1 .again
  let marker := paymentCard "simulation-rollback-soul-payment" true
  let (withAttack, id) ← placeInHand (table [attack, marker] 0) payer attack
  let (ready, payId) ← placeInHand withAttack payer marker
  let rolledBack ← announceWithCharge ready id (some payId)
  return rolledBack.zone (.player payer .hand) == ready.zone (.player payer .hand) &&
    (rolledBack.zone (.player payer .soul)).isEmpty && (rolledBack.zone .stack).isEmpty &&
    rolledBack.chargedThisTurn.isEmpty && rolledBack.poolOf payer == ready.poolOf payer

#guard chargeRollbackScenario == some true

private def weaponFixture (power : Int) (abilities : List Ability := []) : CardDef :=
  { id := ⟨"simulation-warrior-charge-weapon"⟩
    front := { name := "Test warrior weapon", types := [.weapon], subtypes := [.sword, .twoHanded]
               supertypes := [.talent .light, .class_ .warrior], power := some power
               abilities := .activated .action true {} [] none false { body := .prim .weaponAttack } :: abilities } }

-- MON031 uses the owner's Charge history when deriving weapon power.
private def weaponChargeScenario (charge : Bool) : Option Bool := do
  let weapon := weaponFixture 0 [.static_ (some .chargedThisTurn) .self_ (.addPower (.const 3))]
  let payment := paymentCard "simulation-weapon-charge-payment" true
  let (installed, weaponId) ← placeCard (table [weapon, payment]) payer .weapon weapon
  let (holding, id) ← placeInHand installed payer payment
  let ready ← if charge then chargeCard holding id else (putIntoSoul holding payer id).map Prod.fst
  let swing : Action := ⟨.player payer, .attackWeapon weaponId⟩
  let defended ← runActions ready (swing :: (passBoth ++ passBoth))
  let link ← defended.combat.bind CombatChain.activeLink?
  let damage ← finishDamage defended
  let finished ← runActions damage passBoth
  let replenished := finished.setPool payer { actionPoints := 1, resources := 4 }
  let expected := if charge then 3 else 0
  return linkAttackPower defended link == expected &&
    damage.lifeOf opponent == 20 - Int.ofNat expected &&
    (defended.poolOf payer).resources == 4 && weapon.front.power == some 0 &&
    (finished.poolOf payer).actionPoints == 0 && !canAttackWithWeapon replenished payer weaponId

#guard weaponChargeScenario true == some true
#guard weaponChargeScenario false == some true

-- MON032 discounts by number of successful Charges. Extra Soul cards do not
-- count, and the printed cost does not change when the adjusted payment is zero.
private def resourceDiscountScenario (count surcharge expected : Nat) : Option Bool := do
  let attack := attackFixture 7 4
  let payment := paymentCard "simulation-variable-charge-payment" true
  let (holding, id) ← placeInHand (table [attack, payment] 6) payer attack
  let (many, toCharge) ← (List.range count).foldlM (fun (state, ids) _ => do
    let (added, card) ← placeInHand state payer payment
    some (added, card :: ids)) (holding, [])
  let (ready, _) ← placeCard many payer .soul payment
  let (charged, successful) ← toCharge.foldlM (fun (state, n) card => do
    let next ← chargeCard state card
    some (next, n + 1)) (ready, 0)
  let modifier : ContinuousEffect :=
    { id := 1, source := id, controller := payer, target := .nextAttackCard .attackAction
      op := .subCostRes (2 * successful), duration := .thisTurn, timestamp := ⟨1⟩ }
  let tax : ContinuousEffect :=
    { modifier with id := 2, target := .nextActionBy payer, op := .addCostRes surcharge }
  let locked := { charged with activeEffects := [modifier, tax] }
  let paid ← announceWithCharge locked id none
  let attacking ← runActions paid (passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return successful == count && soulCount paid payer == count + 1 &&
    (cardPlayCost attack).resources == 4 && (modifiedCardPlayCost locked payer attack).resources == expected &&
    (paid.poolOf payer).resources == 6 - expected && (paid.poolOf payer).actionPoints == 0 &&
    linkAttackPower attacking link == 7 && attacking.activeEffects.isEmpty

#guard resourceDiscountScenario 0 0 4 == some true
#guard resourceDiscountScenario 1 0 2 == some true
#guard resourceDiscountScenario 2 0 0 == some true
#guard resourceDiscountScenario 2 2 2 == some true
#guard resourceDiscountScenario 3 2 0 == some true

private def openReactions (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: passBoth)

-- MON057–MON059 declare their attack target only if Charge already happened.
private def reactionScenario (reaction : CardDef) (bonus : Int) (charged withWeapon : Bool)
    (lateCharge : Bool := false) : Option Bool := do
  let attack := attackFixture 3 0
  let weapon := weaponFixture 3
  let marker := paymentCard "simulation-reaction-charge-payment" false
  let (withAttack, id) ← placeInHand (table [attack, weapon, marker, reaction]) payer attack
  let (equipped, weaponId) ← placeCard withAttack payer .weapon weapon
  let (holding, payId) ← placeInHand equipped payer marker
  let (ready, reactionId) ← placeInHand holding payer reaction
  let setup ← if charged then chargeCard ready payId else some ready
  let swing := if withWeapon then ⟨.player payer, .attackWeapon weaponId⟩ else play id
  let defending ← runActions setup (swing :: (passBoth ++ passBoth))
  let reacting ← openReactions defending
  let (stacked, events) ← (step 64 reacting (play reactionId)).toOption
  let [layer] := stacked.zone .stack | none
  let before ← reacting.combat.bind CombatChain.activeLink?
  let source ← before.attack
  let payable ← if lateCharge then chargeCard stacked payId else some stacked
  let resolved ← runActions payable passBoth
  let link ← resolved.combat.bind CombatChain.activeLink?
  let damaged ← runActions resolved passBoth
  let expected := 3 + if charged then bonus else 0
  return !canPlayCard setup payer reactionId && canPlayCard reacting payer reactionId &&
    events.contains (.targetedAttack layer source) == charged &&
    ((stacked.layerMeta.get? layer.n).bind (·.attackTarget)) == (if charged then some source else none) &&
    payable.chargedThisTurn.contains payer == (charged || lateCharge) &&
    linkAttackPower resolved link == expected.toNat && damaged.lifeOf opponent == 20 - expected &&
    hasCard resolved .graveyard reaction && (resolved.poolOf payer).resources == 4

#guard [(FabCards.MON.MON_057_R, 3), (FabCards.MON.MON_058_Y, 2), (FabCards.MON.MON_059_B, 1)].all
  fun (card, amount) => [true, false].all fun charged => [true, false].all fun weapon =>
    reactionScenario card amount charged weapon == some true
#guard reactionScenario FabCards.MON.MON_057_R 3 false true true == some true

private def activateBoostedAttack (state : GameState) (hero attack cost : ObjId) : Option GameState :=
  runActions state [⟨.player payer, .activateAbility hero 1 (some attack)⟩,
    ⟨.player payer, .pickShuffleCard (some cost)⟩, ⟨.player payer, .pickShuffleCard none⟩]

-- MON029 and MON030 add power against an attack-action block after Charge.
-- Repeated Soul payments can grant Go Again, but only the final resolution adds an action point.
private def warriorHeroScenario (hero : CardDef) (life : Int) (young withWeapon : Bool) : Option Bool := do
  let strike := attackFixture 4 0
  let weapon := weaponFixture 4
  let payment := paymentCard "simulation-warrior-reaction-soul" true
  let guard := paymentCard "simulation-opposing-block" false
  let blockingAttack := { guard with front := { guard.front with subtypes := [.attack] } }
  let armor : CardDef :=
    { id := ⟨"simulation-unrelated-warrior-armor"⟩
      front := { name := "Test defending armor", types := [.equipment], subtypes := [.chest], defense := some 1 } }
  let board := (table [hero, strike, weapon, payment, blockingAttack, armor]).setLife payer life
  let (seated, source) ← placeCard board payer .hero hero
  let (holding, cost1) ← placeInHand seated payer payment
  let recorded ← chargeCard holding cost1
  let [soul1] ← some (recorded.zone (.player payer .soul)) | none
  let (withSoul, soul2) ← placeCard recorded payer .soul payment
  let (withStrike, id) ← placeInHand withSoul payer strike
  let (equipped, weaponId) ← placeCard withStrike payer .weapon weapon
  let (withBlock, blockId) ← placeInHand equipped opponent blockingAttack
  let (ready, armorId) ← placeCard withBlock opponent .chest armor
  let swing := if withWeapon then ⟨.player payer, .attackWeapon weaponId⟩ else play id
  let defending ← runActions ready (swing :: (passBoth ++ passBoth))
  let armorBlock ← runActions defending [⟨.player opponent, .defendCard armorId⟩]
  let armorLink ← armorBlock.combat.bind CombatChain.activeLink?
  let withAttackBlock ← runActions defending [⟨.player opponent, .defendCard blockId⟩]
  let attackLink ← withAttackBlock.combat.bind CombatChain.activeLink?
  let live ← attackLink.attack
  let reacting ← openReactions withAttackBlock
  let againstArmor ← openReactions armorBlock
  let first ← activateBoostedAttack reacting source live soul1
  let diminished := applyChainLinkMod first payer source [] (.obj .currentAttack) (.addPower (.const (-1))) .thisChainLink
  let fizzled ← runActions diminished passBoth
  let fizzleLink ← fizzled.combat.bind CombatChain.activeLink?
  let resolved ← runActions first passBoth
  let onceLink ← resolved.combat.bind CombatChain.activeLink?
  let second ← activateBoostedAttack resolved source live soul2
  let twice ← runActions second passBoth
  let damaged ← runActions twice passBoth
  let finished ← runActions damaged passBoth
  return hero.isYoungHero == young && hero.front.life == some life && finished.lifeOf payer == life &&
    linkAttackPower armorBlock armorLink == 4 && linkAttackPower withAttackBlock attackLink == 5 &&
    linkAttackPower { withAttackBlock with chargedThisTurn := [] } attackLink == 4 &&
    (activateBoostedAttack againstArmor source live soul1).isNone &&
    (activateBoostedAttack { reacting with chargedThisTurn := [] } source live soul1).isNone &&
    soulCount first payer == 1 && soulCount twice payer == 0 &&
    hasCard first .banished payment && linkHasKeyword resolved onceLink .goAgain &&
    !(linkHasKeyword fizzled fizzleLink .goAgain) && soulCount fizzled payer == 1 &&
    damaged.lifeOf opponent == 16 && (finished.poolOf payer).actionPoints == 1

#guard warriorHeroScenario FabCards.MON.MON_029 40 false false == some true
#guard warriorHeroScenario FabCards.MON.MON_030 20 true true == some true

-- MON033 pays a positive X from Soul, and searches by printed card type and
-- cost only if the controller has charged before the reaction resolves.
private def beaconScenario (count : Nat) (charge pick : Bool) (withWeapon earlier : Bool := false) :
    Option Bool := do
  let strike := attackFixture 3 0
  let weapon := weaponFixture 3
  let material := paymentCard "simulation-beacon-soul-payment" true
  let eligible := { material with
    id := ⟨"simulation-searched-action"⟩
    front := { material.front with cost := some { resources := count } } }
  let expensive := { material with
    id := ⟨"simulation-overpriced-action"⟩
    front := { material.front with cost := some { resources := count + 1 } } }
  let wrongType := { material with
    id := ⟨"simulation-searched-instant"⟩
    front := { material.front with types := [.instant], cost := some {} } }
  let cheaper := { eligible with
    id := ⟨"simulation-cheaper-action"⟩
    front := { eligible.front with cost := some {} } }
  let reaction := FabCards.MON.MON_033_Y
  let initial := (table [strike, weapon, material, eligible, cheaper, expensive, wrongType, reaction]).setPool payer
    { actionPoints := if earlier then 2 else 1, resources := 4 }
  let (withAttack, attackId) ← placeInHand initial payer strike
  let (equipped, weaponId) ← placeCard withAttack payer .weapon weapon
  let (withReaction, reactionId) ← placeInHand equipped payer reaction
  let seeded ← if charge then do
    let (holding, id) ← placeInHand withReaction payer material
    chargeCard holding id
    else some withReaction
  let ready ← (List.range (count - (if charge then 1 else 0))).foldlM (fun state _ =>
    (placeCard state payer .soul material).map Prod.fst) seeded
  let (withEligible, eligibleId) ← placeCard ready payer .deck eligible
  let (withCheaper, cheaperId) ← placeCard withEligible payer .deck cheaper
  let (withExpensive, expensiveId) ← placeCard withCheaper payer .deck expensive
  let (withDeck, wrongId) ← placeCard withExpensive payer .deck wrongType
  let before ← if earlier then do
    let (holding, prevId) ← placeInHand withDeck payer strike
    let defending ← runActions holding (play prevId :: (passBoth ++ passBoth))
    let damaged ← finishDamage defending
    runActions damaged passBoth
    else some withDeck
  let swing := if withWeapon then ⟨.player payer, .attackWeapon weaponId⟩ else play attackId
  let defending ← runActions before (swing :: (passBoth ++ passBoth))
  let reacting ← openReactions defending
  let chain ← reacting.combat
  let targetLink ← if earlier then chain.links[1]? else chain.activeLink?
  let target ← targetLink.attack
  let ids := reacting.zone (.player payer .soul)
  let choose (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let declared ← runActions reacting [play reactionId]
  let selecting ← runActions declared [⟨.player payer, .pickObjectTarget target⟩]
  let reserved ← runActions selecting (ids.map (choose ∘ some))
  let (stacked, events) ← (step 64 reserved (choose none)).toOption
  let resolution ← runActions stacked passBoth
  let resolved ← if charge then do
    let actions := if pick then [choose (some eligibleId), choose none] else [choose none]
    let shuffled ← runActions resolution actions
    runActions shuffled [⟨.chance, .shuffleOrder (shuffled.zone (.player payer .deck)).reverse⟩]
    else some resolution
  let link ← resolved.combat.bind fun chain => chain.links.find? (·.attack == some target)
  let paidDamage ← runActions resolved passBoth
  return ids.length == count && !canPlayCard (reacting.setZone (.player payer .soul) []) payer reactionId &&
    (runActions selecting [choose none]).isNone &&
    (runActions selecting [choose (some expensiveId)]).isNone && soulCount stacked payer == 0 &&
    soulCount reserved payer == count && events.countP (fun | .banished _ _ _ _ => true | _ => false) == count &&
    (stacked.zone (.player payer .banished)).length == count &&
    (legalActions resolution).contains (choose (some eligibleId)) == charge &&
    (legalActions resolution).contains (choose (some cheaperId)) == charge &&
    !(legalActions resolution).contains (choose (some expensiveId)) &&
    !(legalActions resolution).contains (choose (some wrongId)) &&
    hasCard resolved .hand eligible == (charge && pick) &&
    (resolved.zone (.player payer .deck)).length == (if charge && pick then 3 else 4) &&
    linkAttackPower resolved link == 3 + count &&
    paidDamage.lifeOf opponent == (if earlier then 14 else 17 - Int.ofNat count)

#guard beaconScenario 1 true true == some true
#guard beaconScenario 2 true false == some true
#guard beaconScenario 3 false false == some true
#guard beaconScenario 2 false false true == some true
#guard beaconScenario 2 true true true true == some true

-- MON035 counts Light cards among this play's Charge payments and keeps that
-- bonus on every attack of the same chain. Closing the chain clears it.
private def vanguardScenario (selection : List Bool) (earlier : Bool := false) : Option Bool := do
  let lightCount := Int.ofNat (selection.count true)
  let light := paymentCard "simulation-vanguard-light-payment" true
  let other := paymentCard "simulation-vanguard-ordinary-payment" false
  let base := attackFixture 3 1
  let vanguard := FabCards.MON.MON_035_Y
  let subsequent := { base with id := ⟨"simulation-vanguard-followup"⟩ }
  let previous := { base with
    id := ⟨"simulation-vanguard-previous"⟩
    front := { base.front with cost := some { actionPoints := 1 } } }
  let setup := (table [vanguard, subsequent, previous, light, other]).setPool payer
    { actionPoints := if earlier then 4 else 3, resources := 4 }
  let (holding, first) ← placeInHand setup payer vanguard
  let (withSecond, second) ← placeInHand holding payer subsequent
  let (withThird, third) ← placeInHand withSecond payer subsequent
  let (withOldSoul, _) ← placeCard withThird payer .soul light
  let (ready, ids) ← selection.foldlM (fun (state, ids) isLight => do
    let (added, id) ← placeInHand state payer (if isLight then light else other)
    some (added, id :: ids)) (withOldSoul, [])
  let before ← if earlier then do
    let (holding, prevId) ← placeInHand ready payer previous
    let defending ← runActions holding (play prevId :: (passBoth ++ passBoth))
    let damaged ← finishDamage defending
    runActions damaged passBoth
    else some ready
  let selecting ← runActions before [play first]
  let choose (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let reserved ← runActions selecting (ids.map (choose ∘ some))
  let (paid, events) ← (step 64 reserved (choose none)).toOption
  let attacking ← runActions paid (passBoth ++ passBoth)
  let firstLink ← attacking.combat.bind CombatChain.activeLink?
  let firstDamage ← finishDamage attacking
  let firstEnd ← runActions firstDamage passBoth
  let further ← runActions firstEnd (play second :: (passBoth ++ passBoth))
  let nextLink ← further.combat.bind CombatChain.activeLink?
  let damage ← finishDamage further
  let closed ← runActions damage (passBoth ++ passBoth)
  let another ← runActions closed (play third :: (passBoth ++ passBoth))
  let outside ← another.combat.bind CombatChain.activeLink?
  let total := 3 + lightCount.toNat
  let earlierPower := attacking.combat.bind fun chain => chain.links[1]?.map (linkAttackPower attacking)
  return soulCount reserved payer == 1 && soulCount paid payer == selection.length + 1 &&
    paid.chargedThisTurn.count payer == selection.length &&
    events.countP (fun | .charged player _ => player == payer | _ => false) == selection.length &&
    linkAttackPower attacking firstLink == total && linkAttackPower further nextLink == total &&
    earlierPower == (if earlier then some total else none) &&
    firstLink.linkId != nextLink.linkId && closed.combat.isNone && closed.activeEffects.isEmpty &&
    linkAttackPower another outside == 3 && (another.poolOf payer).resources == 1

#guard vanguardScenario [] == some true
#guard vanguardScenario [false] == some true
#guard vanguardScenario [true, false, true] == some true
#guard vanguardScenario [true, false, true] true == some true

private def armWeapons (state : GameState) (source : ObjId) : GameState :=
  let weapons := (state.zone (.player payer .weapon)).filter fun id =>
    (state.characteristics id).any (fun chars => chars.controller == payer && chars.types.contains .weapon)
  let watch := Ability.triggered .onHit false none none { body := .nop }
  let modifiers := weapons.flatMap fun id =>
    [(id, EffectOp.addPower 1), (id, .grantAttackAbility watch)] ++
      (if evalCondition state payer source false .chargedThisTurn then [(id, .allowWeaponAttack)] else [])
  let effects := modifiers.zipIdx.map fun ((id, op), index) =>
    { id := state.nextTimestamp + index, source, controller := payer, target := .obj id, op
      duration := .thisTurn, timestamp := ⟨state.nextTimestamp + index⟩ : ContinuousEffect }
  { state with activeEffects := effects ++ state.activeEffects, nextTimestamp := state.nextTimestamp + effects.length }

private def resolveWeaponReveal (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  let filter : CardFilter := { supertypes := [.talent .light] }
  let body := match (state.zone (.player payer .deck)).head? with
    | none => .nop
    | some top =>
      if (state.objectFace? top).any (cardFaceMatches filter) then
        Effect.seqL [.prim (.moveCard (.declared top) .soul .top false), .prim (.gainLife .controller (.const 1))]
      else .prim (.putChosenDeckCardsOnBottom .controller [top])
  let revealed := { trigger with effect := .bindRevealTopCount .controller 1 filter ⟨0⟩ body }
  finishHit { state with pendingTriggers := [revealed] }

-- MON034 equips every controlled weapon with the same bonus and hit trigger.
-- The extra activation belongs to each weapon and uses the current turn only.
private def ascensionScenario (charged : Bool) : Option Bool := do
  let base := weaponFixture 2
  let left := { base with front := { base.front with subtypes := [.sword, .oneHanded] } }
  let right := { left with id := ⟨"simulation-second-granted-weapon"⟩ }
  let activation : CardDef :=
    { id := ⟨"simulation-weapon-set-enchantment"⟩
      front := { name := "Test weapon setup", types := [.action], keywords := [.goAgain],
                 cost := some { actionPoints := 1 } } }
  let light := paymentCard "simulation-revealed-light-card" true
  let ordinary := paymentCard "simulation-revealed-non-light-card" false
  let filler := paymentCard "simulation-saved-deck-card" false
  let (holding, actionId) ← placeInHand (table [left, right, activation, light, ordinary, filler]) payer activation
  let (first, leftId) ← placeCard holding payer .weapon left
  let (second, rightId) ← placeCard first payer .weapon right
  let (equipped, opposingId) ← placeCard second opponent .weapon left
  let (one, fillerId) ← placeCard equipped payer .deck filler
  let (two, _) ← placeCard one payer .deck ordinary
  let (ready, _) ← placeCard two payer .deck light
  let setup := { ready.setPool payer { actionPoints := 4 } with chargedThisTurn := if charged then [payer] else [] }
  let resolved ← runActions setup (play actionId :: passBoth)
  let active := armWeapons resolved actionId
  let swing (s : GameState) (id : ObjId) :=
    runActions s (⟨.player payer, .attackWeapon id⟩ :: (passBoth ++ passBoth))
  let attacking ← swing active leftId
  let leftLink ← attacking.combat.bind CombatChain.activeLink?
  let firstDamage ← finishDamage attacking
  let withLife ← resolveWeaponReveal firstDamage
  let afterFirst ← runActions withLife passBoth
  let attackingRight ← swing afterFirst rightId
  let rightLink ← attackingRight.combat.bind CombatChain.activeLink?
  let secondDamage ← finishDamage attackingRight
  let withBottom ← resolveWeaponReveal secondDamage
  let afterSecond ← runActions withBottom passBoth
  let expired := afterSecond.expireEffects .thisTurn
  let afterExtra ← if charged then do
    let again ← swing afterSecond leftId
    let stopped := (execPrim again opponent leftId [] (.preventDamageOnce .controller (.const 3))).1
    let damage ← finishDamage stopped
    let finished ← runActions damage passBoth
    if damage.pendingTriggers.isEmpty then some finished else none
    else some afterSecond
  return leftLink.attackSource == some leftId && rightLink.attackSource == some rightId &&
    (resolved.poolOf payer).actionPoints == 4 && linkAttackPower attacking leftLink == 3 &&
    linkAttackPower attackingRight rightLink == 3 && firstDamage.lifeOf opponent == 17 &&
    withLife.lifeOf payer == 21 && hasCard withLife .soul light &&
    withBottom.lifeOf payer == 21 && !hasCard withBottom .soul ordinary &&
    (withBottom.zone (.player payer .deck)).head? == some fillerId &&
    (active.characteristics opposingId).bind (·.power) == some 2 &&
    canAttackWithWeapon afterSecond payer leftId == charged && canAttackWithWeapon afterSecond payer rightId == charged &&
    !canAttackWithWeapon expired payer leftId && !canAttackWithWeapon afterExtra payer leftId &&
    canAttackWithWeapon afterExtra payer rightId == charged && afterExtra.lifeOf opponent == 14

#guard ascensionScenario true == some true
#guard ascensionScenario false == some true

end FabTest.MonWarriorSimulations
