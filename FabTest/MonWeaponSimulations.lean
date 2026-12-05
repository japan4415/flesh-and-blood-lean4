module

import FabTest.CruSimulationFixtures
import FabCards.MON
meta import FabTest.CruSimulationFixtures
meta import FabCards.MON

/-! # Monarch Warrior weapon attack sequences -/

namespace FabTest.MonWeaponSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 5, resources := 6 }

private def axe (name : String) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.weapon], subtypes := [.axe, .oneHanded], power := some 2
               abilities := [.activated .action true { resources := 1 } [] none false
                 { body := .prim .weaponAttack }] } }

private def action (name : String) (body : Effect) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], keywords := [.goAgain]
               cost := some { actionPoints := 1, resources := 1 }, playEffect := some { body } } }

private def swing (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (⟨.player payer, .attackWeapon id⟩ :: (passBoth ++ passBoth))

private def deal (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def finish (s : GameState) : Option GameState := do
  let damaged ← deal s
  runActions damaged passBoth

private def linkOf (state : GameState) : Option ChainLink :=
  state.combat.bind CombatChain.activeLink?

private def resolveOnlyTrigger (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

-- MON110–MON112 grant the next weapon attack both the bonus and a hit trigger.
-- The additional activation belongs to the weapon that hit.
private def pilgrimageScenario (bonus : Int) (hit : Bool) : Option Bool := do
  let additional := Effect.grant (.obj .currentAttack) .additionalWeaponAttack .thisTurn
  let setup := action "simulation-next-axe-hit-reuse" (.seqL
    [.grant (.nextAttack .weaponAttack) (.addPower (.const bonus)) .thisTurn,
     .grant (.nextAttack .weaponAttack) (.grantTrigger .onHit none additional) .thisTurn])
  let left := axe "simulation-reusable-left-axe"
  let right := axe "simulation-unrelated-right-axe"
  let (holding, id) ← placeInHand (table [left, right, setup]) payer setup
  let (first, source) ← placeCard holding payer .weapon left
  let (ready, unrelated) ← placeCard first payer .weapon right
  let resolved ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let attacking ← swing resolved source
  let link ← linkOf attacking
  let shielded := if hit then attacking else
    (execPrim attacking opponent source [] (.preventDamageOnce .controller (.const (2 + bonus)))).1
  let damage ← deal shielded
  let promised ← if hit then do
    let [trigger] ← some damage.pendingTriggers | none
    runActions damage ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
    else some damage
  let finished ← runActions promised passBoth
  let rightAttack ← swing finished unrelated
  let otherLink ← linkOf rightAttack
  let last ← if hit then swing finished source else some finished
  let lastLink ← linkOf last
  return linkAttackPower attacking link == (2 + bonus).toNat &&
    damage.lifeOf opponent == (if hit then 38 - bonus else 40) &&
    canAttackWithWeapon finished payer source == hit &&
    canAttackWithWeapon finished payer unrelated && linkAttackPower rightAttack otherLink == 2 &&
    (!hit || (linkAttackPower last lastLink == 2 && last.activeEffects.isEmpty))

#guard pilgrimageScenario 3 true == some true
#guard pilgrimageScenario 2 false == some true
#guard pilgrimageScenario 1 true == some true

private def permitAnotherAttack (state : GameState) (weapon : ObjId) : GameState :=
  let effect : ContinuousEffect := {
    id := state.nextTimestamp, source := weapon, controller := payer, target := .obj weapon
    op := .allowSecondWeaponAttack, timestamp := ⟨state.nextTimestamp⟩ }
  { state with activeEffects := effect :: state.activeEffects, nextTimestamp := state.nextTimestamp + 1 }

-- MON113–MON115 supplement the next weapon attack's bonus with power for the
-- source weapon when that attack receives an attack-action block.
private def plowScenario (setup : CardDef) (bonus : Nat) (attackAction : Bool) : Option Bool := do
  let weapon := axe "simulation-plow-axe"
  let defender : CardDef :=
    { id := ⟨"simulation-defender-under-plow"⟩
      front := { name := "Test defender", types := [.action], subtypes := if attackAction then [.attack] else [],
                 defense := some 2 } }
  let (holding, id) ← placeInHand (table [weapon, setup, defender]) payer setup
  let (equipped, source) ← placeCard holding payer .weapon weapon
  let (withBlock, block) ← placeInHand equipped opponent defender
  let (ready, laterBlock) ← placeInHand withBlock opponent defender
  let resolved ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let attacking ← swing resolved source
  let before ← linkOf attacking
  let defended ← runActions attacking [⟨.player opponent, .defendCard block⟩, ⟨.player opponent, .defendDone⟩]
  let adjusted ← if attackAction then resolveOnlyTrigger defended else some defended
  let link ← linkOf adjusted
  let done ← runActions adjusted (passBoth ++ passBoth ++ passBoth)
  let second ← swing (permitAnotherAttack done source) source
  let next ← linkOf second
  let announced ← runActions second [⟨.player opponent, .defendCard laterBlock⟩, ⟨.player opponent, .defendDone⟩]
  let expected := 2 + bonus + if attackAction then 1 else 0
  return linkAttackPower attacking before == 2 + bonus && linkAttackPower adjusted link == expected &&
    defended.pendingTriggers.length == (if attackAction then 1 else 0) &&
    announced.pendingTriggers.isEmpty && linkAttackPower second next == (if attackAction then 3 else 2) &&
    done.lifeOf opponent == 42 - Int.ofNat expected &&
    (done.characteristics source).bind (·.power) == some (if attackAction then 3 else 2) &&
    ((done.expireEffects .thisTurn).characteristics source).bind (·.power) == some 2

#guard [(FabCards.MON.MON_113_R, 3), (FabCards.MON.MON_114_Y, 2), (FabCards.MON.MON_115_B, 1)].all
  fun (card, bonus) => [true, false].all fun defendingAttack => plowScenario card bonus defendingAttack == some true

-- MON116–MON118 observe an earlier weapon attack even if its damage was
-- prevented. Their effect can be consumed by a subsequent attack action.
private def secondSwingScenario (bonus : Int) (sawWeapon : Bool) : Option Bool := do
  let weapon := axe "simulation-first-swing-axe"
  let strike : CardDef :=
    { id := ⟨"simulation-other-swing-attack"⟩, front :=
        { name := "Test subsequent attack", types := [.action], subtypes := [.attack], power := some 2
          cost := some { actionPoints := 1 } } }
  let typical := action "simulation-second-swing-setup" .nop
  let (equipped, weaponId) ← placeCard (table [weapon, strike, typical]) payer .weapon weapon
  let (withFirst, first) ← placeInHand equipped payer strike
  let (withSecond, second) ← placeInHand withFirst payer strike
  let (withThird, third) ← placeInHand withSecond payer strike
  let (ready, spell) ← placeInHand withThird payer typical
  let announce (s : GameState) (id : ObjId) :=
    runActions s (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))
  let onChain ← if sawWeapon then swing ready weaponId else announce ready first
  let history ← linkOf onChain
  let shielded := (execPrim onChain opponent weaponId [] (.preventDamageOnce .controller (.const 2))).1
  let finished ← finish shielded
  let closed ← runActions finished passBoth
  let boost := if history.attackSource.isSome then
    Effect.grant (.nextAttack .any) (.addPower (.const bonus)) .thisTurn else .nop
  let updated := action typical.id.val boost
  let withSetup := { closed with cards := ⟨[weapon, strike, updated]⟩ }
  let resolved ← runActions withSetup (⟨.player payer, .playCard spell⟩ :: passBoth)
  let later ← announce resolved second
  let aimed ← linkOf later
  let done ← finish later
  let last ← announce done third
  let next ← linkOf last
  return closed.lifeOf opponent == 40 && linkAttackPower later aimed == (2 + if sawWeapon then bonus else 0).toNat &&
    linkAttackPower last next == 2 && last.activeEffects.isEmpty

#guard secondSwingScenario 4 true == some true
#guard secondSwingScenario 3 false == some true
#guard secondSwingScenario 2 true == some true

-- MON105 and MON106 compare the most recent attack this turn. The two axes
-- can accumulate separate bonuses if an additional attack is allowed.
private def hatchetScenario (interrupt : Bool) : Option Bool := do
  let body := FabCards.MON.MON_105
  let mind := FabCards.MON.MON_106
  let other : CardDef := { id := ⟨"intervening-attack"⟩, front := {
    name := "Intervening attack", types := [.action], subtypes := [.attack], power := some 1,
    cost := some { actionPoints := 1 } } }
  let (withBody, bodyId) ← placeCard (table [body, mind, other]) payer .weapon body
  let (withMind, mindId) ← placeCard withBody payer .weapon mind
  let (ready, card) ← placeInHand withMind payer other
  let attack (state : GameState) (weapon : ObjId) (expectTrigger : Bool) : Option (GameState × Nat) := do
    let opened ← runActions state (⟨.player payer, .attackWeapon weapon⟩ :: passBoth)
    if opened.pendingTriggers.length != (if expectTrigger then 1 else 0) then none else
    let powered ← if expectTrigger then resolveOnlyTrigger opened else some opened
    let attacking ← runActions powered passBoth
    let link ← linkOf attacking
    let done ← finish attacking
    return (done, linkAttackPower attacking link)
  let start := permitAnotherAttack (permitAnotherAttack ready bodyId) mindId
  let (first, body1) ← attack start bodyId false
  let closed ← runActions first passBoth
  let (second, mind1) ← attack closed mindId true
  let afterSecond ← if interrupt then do
      let intervening ← runActions second (⟨.player payer, .playCard card⟩ :: (passBoth ++ passBoth))
      finish intervening
    else some second
  let (third, body2) ← attack afterSecond bodyId (!interrupt)
  let (fourth, mind2) ← attack third mindId true
  let cleanup ← (microStep { fourth with pending := [.endTurnCleanup payer] }).map Prod.fst
  let reset := (closeCombatChainStep cleanup).1.expireEffects .thisTurn
  let newTurn := { reset.setPool payer { actionPoints := 1, resources := 1 } with
    turn := reset.turn + 1, pending := [.priority payer 0] }
  let (_, fresh) ← attack newTurn bodyId false
  return [body1, mind1, body2, mind2] == [2, 3, if interrupt then 2 else 3, 4] &&
    fourth.lifeOf opponent == 28 && fresh == 2 && newTurn.attackNamesThisTurn.isEmpty

#guard hatchetScenario false == some true
#guard hatchetScenario true == some true

-- MON107 counts weapon attacks whether or not they hit and removes at most
-- one negative-defense counter after the player accepts the end-phase choice.
private def dynamoScenario (swingTwice accept sameWeapon : Bool) : Option Bool := do
  let boots := FabCards.MON.MON_107
  let left := axe "simulation-dynamo-left"
  let right := axe "simulation-dynamo-right"
  let (equipped, source) ← placeCard (table [boots, left, right]) payer .legs boots
  let (withLeft, one) ← placeCard equipped payer .weapon left
  let (ready, two) ← placeCard withLeft payer .weapon right
  let marked := updateSingleObject (permitAnotherAttack ready one) source (·.addCounterVal .minusOneDefense 2)
  let strike (s : GameState) (weapon : ObjId) : Option GameState := do
    let declared ← swing s weapon
    let blocked := (execPrim declared opponent weapon [] (.preventDamageOnce .controller (.const 2))).1
    finish blocked
  let first ← strike marked one
  let second ← if swingTwice then strike first (if sameWeapon then one else two) else some first
  let closed ← runActions second passBoth
  let opening ← ((advance 64 { closed with pending := [.endPhaseStart payer] } []).toOption).map Prod.fst
  let settled ← if swingTwice then do
    let [trigger] ← some opening.pendingTriggers | none
    runActions opening [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩,
      ⟨.player payer, .pickMay accept⟩]
    else some opening
  return opening.pendingTriggers.length == (if swingTwice then 1 else 0) && settled.lifeOf opponent == 40 &&
    (settled.obj? source).map (·.counterCount .minusOneDefense) ==
      some (if swingTwice && accept then 1 else 2)

#guard dynamoScenario true true true == some true
#guard dynamoScenario true false false == some true
#guard dynamoScenario false true false == some true

-- MON108 destroys the equipment to boost each weapon attack this turn,
-- while leaving an attack action between the two attacks at base power.
private def gallantryScenario : Option Bool := do
  let armor := FabCards.MON.MON_108
  let left := axe "simulation-gallantry-left"
  let right := axe "simulation-gallantry-right"
  let strike : CardDef :=
    { id := ⟨"simulation-gallantry-action"⟩
      front := { name := "Test attack action", types := [.action], subtypes := [.attack], power := some 2
                 cost := some { actionPoints := 1 } } }
  let (installed, source) ← placeCard (table [armor, left, right, strike]) payer .arms armor
  let (withLeft, one) ← placeCard installed payer .weapon left
  let (withRight, two) ← placeCard withLeft payer .weapon right
  let (ready, attackId) ← placeInHand withRight payer strike
  let paid ← runActions ready [⟨.player payer, .activateAbility source 0 none⟩]
  let resolved ← runActions paid passBoth
  let first ← swing resolved one
  let firstLink ← linkOf first
  let fighting ← finish first
  let next ← runActions fighting (⟨.player payer, .playCard attackId⟩ :: (passBoth ++ passBoth))
  let nextLink ← linkOf next
  let advanced ← finish next
  let second ← swing advanced two
  let secondLink ← linkOf second
  return (paid.zone (.player payer .arms)).isEmpty && (paid.poolOf payer).resources == 5 &&
    (paid.poolOf payer).actionPoints == 4 && (resolved.poolOf payer).actionPoints == 5 &&
    linkAttackPower first firstLink == 3 && linkAttackPower next nextLink == 2 &&
    linkAttackPower second secondLink == 3

#guard gallantryScenario == some true

-- MON109 grants power and Dominate for axes throughout this turn.
private def spillScenario : Option Bool := do
  let left := axe "simulation-spill-first-axe"
  let right := axe "simulation-spill-second-axe"
  let ordinary := { axe "simulation-spill-sword" with front :=
    { left.front with subtypes := [.sword, .oneHanded] } }
  let setup := FabCards.MON.MON_109_R
  let block : CardDef :=
    { id := ⟨"simulation-spill-defender"⟩
      front := { name := "Test block", types := [.action], defense := some 1 } }
  let (withLeft, one) ← placeCard (table [left, right, ordinary, setup, block]) payer .weapon left
  let (withRight, two) ← placeCard withLeft payer .weapon right
  let (withSword, sword) ← placeCard withRight payer .weapon ordinary
  let (withBlock, block1) ← placeInHand withSword opponent block
  let (ready, block2) ← placeInHand withBlock opponent block
  let (holding, source) ← placeInHand ready payer setup
  let resolved ← runActions holding (⟨.player payer, .playCard source⟩ :: passBoth)
  let first ← swing resolved one
  let chain ← linkOf first
  let blocked ← runActions first [⟨.player opponent, .defendCard block1⟩]
  let secondDefense : Action := ⟨.player opponent, .defendCard block2⟩
  let finished ← finish blocked
  let second ← swing finished two
  let next ← linkOf second
  let after ← finish second
  let swordAttack ← swing after sword
  let neutral ← linkOf swordAttack
  return linkAttackPower first chain == 4 && !((legalActions blocked).contains secondDefense) &&
    linkAttackPower second next == 4 && linkHasKeyword second next .dominate &&
    linkAttackPower swordAttack neutral == 2 && !linkHasKeyword swordAttack neutral .dominate &&
    (resolved.characteristics one).any (·.keywords.contains .dominate) &&
    (resolved.characteristics sword).all (!·.keywords.contains .dominate) &&
    (resolved.expireEffects .thisTurn).activeEffects.isEmpty

#guard spillScenario == some true

private def raydnScenario (charge : Bool) : Option Bool := do
  let weapon := FabCards.MON.MON_031
  let assault := FabCards.MON.MON_054_R
  let material := action "simulation-charge-material" .nop
  let (withSword, source) ← placeCard (table [weapon, assault, material]) payer .weapon weapon
  let (withSoul, _) ← placeCard withSword payer .soul material
  let (withAttack, card) ← placeInHand withSoul payer assault
  let (ready, payment) ← placeInHand withAttack payer material
  let declaring ← runActions ready [⟨.player payer, .playCard card⟩, ⟨.player payer, .pickMay charge⟩]
  let paid ← if charge then runActions declaring [⟨.player payer, .pickHandCostCard payment⟩] else some declaring
  let fighting ← runActions paid (passBoth ++ passBoth)
  let finished ← finish fighting
  let closed ← runActions finished passBoth
  let defending ← swing closed source
  let link ← linkOf defending
  let result ← finish defending
  let (expired, _) ← microStep { result with pending := [.endTurnCleanup payer] }
  return linkAttackPower defending link == (if charge then 3 else 0) &&
    (defending.poolOf payer).resources == 5 &&
    (ready.zone (.player payer .soul)).length == 1 &&
    (expired.zone (.player payer .soul)).length == (if charge then 2 else 1) &&
    objEffectivePower expired source == some 0

#guard raydnScenario true == some true
#guard raydnScenario false == some true

private def galaxxiScenario (fromBanish hit : Bool) : Option Bool := do
  let weapon := FabCards.MON.MON_155
  let instant : CardDef := { id := ⟨"instant-from-banishment"⟩, front := {
    name := "Instant from banishment", types := [.instant], cost := some {},
    abilities := [.static_ none .self_ .playableFromBanished] } }
  let wall : CardDef := { id := ⟨"galaxxi-test-wall"⟩, front := {
    name := "Galaxxi test wall", types := [.action], defense := some 3 } }
  let origin := if fromBanish then ZoneKind.banished else .hand
  let (equipped, sword) ← placeCard (table [weapon, instant, wall]) payer .weapon weapon
  let (withInstant, card) ← placeCard equipped payer origin instant
  let (ready, block) ← placeInHand withInstant opponent wall
  let attacking ← runActions ready (⟨.player payer, .attackWeapon sword⟩ :: passBoth)
  let before ← linkOf attacking
  let armed ← runActions attacking (⟨.player payer, .playCard card⟩ :: passBoth)
  let defending ← runActions armed passBoth
  let link ← linkOf defending
  let blocked ← if hit then some defending else runActions defending [⟨.player opponent, .defendCard block⟩]
  let physical ← deal blocked
  let resolved ← if hit then resolveOnlyTrigger physical else some physical
  let damage := if fromBanish then 3 else 1
  return linkAttackPower attacking before == 1 && linkAttackPower defending link == damage &&
    physical.pendingTriggers.length == (if hit then 1 else 0) &&
    physical.lifeOf opponent == 40 - (if hit then Int.ofNat damage else 0) &&
    resolved.lifeOf opponent == physical.lifeOf opponent - (if hit then 1 else 0) &&
    resolved.hasDealtArcaneDamage payer true == hit

#guard [true, false].all fun fromBanish => [true, false].all fun hit => galaxxiScenario fromBanish hit == some true

end FabTest.MonWeaponSimulations
