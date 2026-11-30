module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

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

private def setWeaponPower (state : GameState) (weapon : ObjId) (bonus : Int) : GameState :=
  let effect : ContinuousEffect :=
    { id := state.nextTimestamp, source := weapon, controller := payer, target := .obj weapon
      op := .addPower bonus, duration := .thisTurn, timestamp := ⟨state.nextTimestamp⟩ }
  { state with activeEffects := effect :: state.activeEffects, nextTimestamp := state.nextTimestamp + 1 }

-- MON113–MON115 supplement the next weapon attack's bonus with power for the
-- source weapon when that attack receives an attack-action block.
private def plowScenario (bonus : Int) (attackAction : Bool) : Option Bool := do
  let setup := action "simulation-next-weapon-defended" (.grant (.nextAttack .weaponAttack) (.addPower (.const bonus)) .thisTurn)
  let weapon := axe "simulation-plow-axe"
  let defender : CardDef :=
    { id := ⟨"simulation-defender-under-plow"⟩
      front := { name := "Test defender", types := [.action], subtypes := if attackAction then [.attack] else [],
                 defense := some 2 } }
  let (holding, id) ← placeInHand (table [weapon, setup, defender]) payer setup
  let (equipped, source) ← placeCard holding payer .weapon weapon
  let (ready, block) ← placeInHand equipped opponent defender
  let resolved ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let attacking ← swing resolved source
  let before ← linkOf attacking
  let defended ← runActions attacking [⟨.player opponent, .defendCard block⟩]
  let link ← linkOf defended
  let qualifies := link.defending.any fun id =>
    (defended.characteristics id).any fun face => face.types.contains .action && face.subtypes.contains .attack
  let adjusted := if qualifies then setWeaponPower defended source 1 else defended
  let done ← finish adjusted
  let expected := 2 + bonus + if attackAction then 1 else 0
  return linkAttackPower attacking before == (2 + bonus).toNat && linkAttackPower adjusted link == expected.toNat &&
    done.lifeOf opponent == 42 - expected &&
    (done.characteristics source).bind (·.power) == some (if attackAction then 3 else 2) &&
    ((done.expireEffects .thisTurn).characteristics source).bind (·.power) == some 2

#guard plowScenario 3 true == some true
#guard plowScenario 2 false == some true
#guard plowScenario 1 true == some true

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
private def hatchetScenario : Option Bool := do
  let body := axe "simulation-body-axe"
  let mind := axe "simulation-mind-axe"
  let (withBody, bodyId) ← placeCard (table [body, mind]) payer .weapon body
  let (ready, mindId) ← placeCard withBody payer .weapon mind
  let grant (weapon : ObjId) : ContinuousEffect :=
    { id := weapon.n, source := weapon, controller := payer, target := .obj weapon
      op := .allowWeaponAttack, duration := .thisTurn, timestamp := ⟨0⟩ }
  let attack (state : GameState) (weapon companion : ObjId)
      (previous : Option (Nat × ObjId)) : Option (GameState × Nat × Option (Nat × ObjId)) := do
    let attacking ← swing state weapon
    let link ← linkOf attacking
    let adjusted := if previous == some (state.turn, companion) then setWeaponPower attacking weapon 1 else attacking
    let done ← finish adjusted
    return (done, linkAttackPower adjusted link, link.attackSource.map (state.turn, ·))
  let start := { ready with activeEffects := [grant bodyId, grant mindId] }
  let (first, body1, afterFirst) ← attack start bodyId mindId none
  let closed ← runActions first passBoth
  let (second, mind1, afterSecond) ← attack closed mindId bodyId afterFirst
  let (third, body2, afterThird) ← attack second bodyId mindId afterSecond
  let (fourth, mind2, afterFourth) ← attack third mindId bodyId afterThird
  let cleanup ← (microStep { fourth with pending := [.endTurnCleanup payer] }).map Prod.fst
  let reset := (closeCombatChainStep cleanup).1.expireEffects .thisTurn
  let newTurn := { reset.setPool payer { actionPoints := 1, resources := 1 } with
    turn := reset.turn + 1, pending := [.priority payer 0] }
  let (_, fresh, _) ← attack newTurn bodyId mindId afterFourth
  return [body1, mind1, body2, mind2] == [2, 3, 3, 4] && fourth.lifeOf opponent == 28 && fresh == 2

#guard hatchetScenario == some true

-- MON107 counts weapon attacks whether or not they hit and removes at most
-- one negative-defense counter after the player accepts the end-phase choice.
private def dynamoScenario (swingTwice accept : Bool) : Option Bool := do
  let boots : CardDef :=
    { id := ⟨"simulation-two-weapon-swings-boots"⟩
      front := { name := "Test boots", types := [.equipment], subtypes := [.legs],
                 defense := some 1, keywords := [.battleworn] } }
  let left := axe "simulation-dynamo-left"
  let right := axe "simulation-dynamo-right"
  let (equipped, source) ← placeCard (table [boots, left, right]) payer .legs boots
  let (withLeft, one) ← placeCard equipped payer .weapon left
  let (ready, two) ← placeCard withLeft payer .weapon right
  let marked := updateSingleObject ready source (·.addCounterVal .minusOneDefense 2)
  let strike (s : GameState) (weapon : ObjId) : Option (GameState × Bool) := do
    let declared ← swing s weapon
    let chain ← linkOf declared
    let blocked := (execPrim declared opponent weapon [] (.preventDamageOnce .controller (.const 2))).1
    let stopped ← finish blocked
    return (stopped, chain.attackSource.isSome)
  let (first, oneWeapon) ← strike marked one
  let (second, twoWeapon) ← if swingTwice then strike first two else some (first, false)
  let closed ← runActions second passBoth
  let waiting := if oneWeapon && twoWeapon then
    registerDelayedEffect closed payer source (.phase .endPhase)
      (.may (.prim (.removeCounter .self_ .minusOneDefense (.const 1))) .nop)
    else closed
  let opening ← ((advance 64 { waiting with pending := [.endPhaseStart payer] } []).toOption).map Prod.fst
  let settled ← if swingTwice then do
    let [trigger] ← some opening.pendingTriggers | none
    runActions opening [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩,
      ⟨.player payer, .pickMay accept⟩]
    else some opening
  return opening.pendingTriggers.length == (if swingTwice then 1 else 0) && settled.lifeOf opponent == 40 &&
    (settled.obj? source).map (·.counterCount .minusOneDefense) ==
      some (if swingTwice && accept then 1 else 2)

#guard dynamoScenario true true == some true
#guard dynamoScenario true false == some true
#guard dynamoScenario false true == some true

-- MON108 destroys the equipment to boost each weapon attack this turn,
-- while leaving an attack action between the two attacks at base power.
private def gallantryScenario : Option Bool := do
  let armor : CardDef :=
    { id := ⟨"simulation-all-weapons-activation-armor"⟩
      front := { name := "Test arms equipment", types := [.equipment], subtypes := [.arms],
                 defense := some 1, keywords := [.battleworn]
                 abilities := [.activated .action false { resources := 1 } [{ cost := .destroySelf }] none true
                   { body := .grant (.allAttacks .weaponAttack) (.addPower (.const 1)) .thisTurn }] } }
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
  let setup := action "simulation-all-axes-spell" .nop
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
  let apply (state : GameState) (id : ObjId) : GameState :=
    if !(state.characteristics id).any (·.subtypes.contains .axe) then state else
      let buff := setWeaponPower state id 2
      let dominate : ContinuousEffect :=
        { id := buff.nextTimestamp, source, controller := payer, target := .weaponAttacks id
          op := .grantKeyword .dominate, duration := .thisTurn, timestamp := ⟨buff.nextTimestamp⟩ }
      { buff with activeEffects := dominate :: buff.activeEffects, nextTimestamp := buff.nextTimestamp + 1 }
  let enhanced := (resolved.zone (.player payer .weapon)).foldl apply resolved
  let first ← swing enhanced one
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
    (enhanced.expireEffects .thisTurn).activeEffects.isEmpty

#guard spillScenario == some true

end FabTest.MonWeaponSimulations
