module

import FabTest.CruSimulationFixtures
import FabCards.CRU
import FabCards.MON
meta import FabTest.CruSimulationFixtures
meta import FabCards.CRU
meta import FabCards.MON

/-! # Monarch Runeblade targeted arcane attacks -/

namespace FabTest.MonRunebladeArcaneSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) : GameState :=
  let base : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 2, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((base.setLife payer 20).setLife opponent 20).setPool payer { resources := 3, actionPoints := 1 }

-- MON232–MON237 choose the hero during announcement and deal arcane damage
-- before physical attack damage. Arcane-only prevention leaves combat intact.
private def arcaneAttackScenario (power : Int) (cost arcane : Nat) (targetSelf prevent : Bool) :
    Option Bool := do
  let effect : EffectDef :=
    { body := .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const arcane)),
      targets := [{ kind := .hero }] }
  let attack : CardDef :=
    { id := ⟨"simulation-generic-targeted-arcane-attack"⟩
      front := { name := "Test attack with arcane damage", types := [.action], subtypes := [.attack],
                 power := some power, defense := some 3, cost := some { actionPoints := 1, resources := cost }
                 supertypes := [.class_ .runeblade], playEffect := some effect } }
  let target := if targetSelf then payer else opponent
  let (holding, id) ← placeInHand (table [attack]) payer attack
  let ready := if prevent then (execPrim holding target id []
    (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane))).1 else holding
  let announcing ← runActions ready [⟨.player payer, .playCard id⟩]
  let choose (hero : PlayerId) : Action := ⟨.player payer, .pickHeroTarget hero⟩
  let (paid, events) ← (step 64 announcing (choose target)).toOption
  let [layer] ← some (paid.zone .stack) | none
  let defending ← runActions paid (passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let actual := arcane - if prevent then 1 else 0
  return (legalActions announcing).contains (choose payer) &&
    (legalActions announcing).contains (choose opponent) &&
    (runActions announcing [choose ⟨2⟩]).isNone &&
    events.contains (.targetedHero layer target) &&
    paid.lifeOf payer == 20 && paid.lifeOf opponent == 20 &&
    (paid.poolOf payer).resources == 3 - cost && (paid.poolOf payer).actionPoints == 0 &&
    defending.arcaneDamageDealtTo payer target == actual &&
    defending.lifeOf payer == 20 - (if targetSelf then actual else 0) &&
    defending.lifeOf opponent == 20 - (if targetSelf then 0 else actual) &&
    linkAttackPower defending link == power.toNat &&
    hit.lifeOf opponent == defending.lifeOf opponent - power

#guard [3, 2, 1].all fun power => [true, false].all fun targetSelf => [true, false].all fun prevent =>
  arcaneAttackScenario power 1 2 targetSelf prevent == some true

#guard [3, 2, 1].all fun power => [true, false].all fun targetSelf => [true, false].all fun prevent =>
  arcaneAttackScenario power 0 1 targetSelf prevent == some true


private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def finishDamage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

-- MON231 declares X and its damage recipient before revealing the top X+3.
private def sonataScenario (x want : Nat) (targetSelf short : Bool) (noMatches : Bool := false) : Option Bool := do
  let spell := FabCards.MON.MON_231_R
  let attack : CardDef :=
    { id := ⟨"simulation-revealed-attack"⟩
      front := { name := "Test revealed attack", types := [.action], subtypes := [.attack] } }
  let action : CardDef :=
    { id := ⟨"simulation-revealed-nonattack"⟩
      front := { name := "Test revealed action", types := [.action] } }
  let instant : CardDef :=
    { id := ⟨"simulation-revealed-instant"⟩
      front := { name := "Test revealed instant", types := [.instant] } }
  let target := if targetSelf then payer else opponent
  let initial := (table [spell, attack, action, instant]).setPool payer { resources := 6, actionPoints := 1 }
  let (held, card) ← placeInHand initial payer spell
  let ordered := if noMatches then [attack, instant] else if short then [attack, action]
    else [attack, action, instant, attack, action, attack, action]
  let ready ← ordered.reverse.foldlM (fun state defn =>
    (placeCard state payer .deck defn).map Prod.fst) held
  let announced ← runActions ready [play card, ⟨.player payer, .pickHeroTarget target⟩]
  let pickX (amount : Nat) : Action := ⟨.player payer, .pickVariableResources (some amount)⟩
  let paid ← runActions announced [pickX x]
  let [layer] ← some (paid.zone .stack) | none
  let layerInfo ← paid.layerMeta.get? layer.n
  let value ← layerInfo.variableResources
  let halfPassed ← runActions paid [⟨.player payer, .pass⟩]
  let (viewReady, revealEvents) ← (step 64 halfPassed ⟨.player opponent, .pass⟩).toOption
  let deck := Zone.player payer .deck
  let viewed := (paid.zone deck).take (value + 3)
  let attackFilter := CardFilter.attackAction
  let actionFilter := { CardFilter.any with types := [.action], excludeSubtypes := [.attack] }
  let matching := viewed.filter fun id => (paid.objectFace? id).any (cardFaceMatches attackFilter)
  let bound := viewed.countP fun id => (paid.objectFace? id).any (cardFaceMatches actionFilter)
  let revealIds := revealEvents.filterMap fun
    | .revealed player object _ => if player == payer then some object else none
    | _ => none
  let cap := min matching.length bound
  let take := min want cap
  let pick (id : ObjId) : Action := ⟨.player payer, .pickShuffleCard (some id)⟩
  let chosen ← runActions viewReady ((matching.take take).map pick)
  let confirm : Action := ⟨.player payer, .pickShuffleCard none⟩
  let (shuffling, moveEvents) ← if cap > 0 then (step 64 chosen confirm).toOption else some (chosen, [])
  let toHand := moveEvents.countP fun
    | .moved _ _ (.player owner .deck) (.player recipient .hand) => owner == payer && recipient == payer
    | _ => false
  let reorder : Action := ⟨.chance, .shuffleOrder (shuffling.zone deck).reverse⟩
  let resolved ← runActions shuffling [reorder]
  let expectedBound : Nat := if noMatches then 0 else if short || x == 0 || x == 1 then 1 else 2
  return value == x && layerInfo.heroTarget == some target && !(legalActions announced).contains (pickX 4) &&
    (paid.poolOf payer).resources == 6 - 2 * x &&
    (paid.poolOf payer).actionPoints == 0 && revealIds == viewed &&
    viewed.length == min ordered.length (x + 3) && bound == expectedBound &&
    (viewed.filter (fun id => !matching.contains id)).all (fun id => !(legalActions viewReady).contains (pick id)) &&
    ((paid.zone deck).drop (x + 3)).all (fun id => !(legalActions viewReady).contains (pick id)) &&
    (take != cap || matching.all (fun id => !(legalActions chosen).contains (pick id))) &&
    toHand == take && (shuffling.zone (.player payer .hand)).length == take &&
    shuffling.arcaneDamageDealtTo payer target == take &&
    moveEvents.countP (fun event => match event with | .damageDealt _ .arcane _ => true | _ => false) ==
      (if take > 0 then 1 else 0) &&
    (shuffling.zone .stack) == [layer] && (resolved.zone .stack).isEmpty &&
    resolved.zone deck == (shuffling.zone deck).reverse &&
    resolved.arcaneDamageDealtTo payer target == take &&
    resolved.lifeOf target == 20 - take && (resolved.poolOf payer).actionPoints == 1 &&
    (resolved.zone (.player payer .banished)).length == 1 &&
    (resolved.zone (.player payer .graveyard)).isEmpty

#guard [0, 1, 2, 3].all fun x => [0, 1, 2, 3].all fun want =>
  [true, false].all fun self => [true, false].all fun short =>
    sonataScenario x want self short == some true
#guard sonataScenario 0 1 false true true == some true


private inductive PriorStrike where
  | none | weapon | card
  deriving BEq

-- MON230 pays the demolition cost only after both kinds of action card
-- have been played. A weapon attack alone does not meet that prerequisite.
private def ironweaveScenario (strike : PriorStrike) (nonAttack fromBanished : Bool) : Option Bool := do
  let chest := FabCards.MON.MON_230
  let attack : CardDef :=
    { id := ⟨"simulation-earlier-attack"⟩
      front := { name := "Test prior attack action", types := [.action], subtypes := [.attack],
                 power := some 1, cost := some { actionPoints := 1 } } }
  let utility : CardDef :=
    { id := ⟨"simulation-earlier-nonattack"⟩
      front := { name := "Test prior non-attack action", types := [.action], keywords := [.goAgain],
                 cost := some { actionPoints := 1 } } }
  let weapon : CardDef :=
    { id := ⟨"simulation-equipment-condition-weapon"⟩
      front := { name := "Test alternative weapon attack", types := [.weapon], subtypes := [.oneHanded],
                 power := some 1, abilities := [.activated .action true {} [] none false
                   { body := .prim .weaponAttack }] } }
  let initial := (table [chest, attack, utility, weapon]).setPool payer { resources := 3, actionPoints := 2 }
  let (equipped, source) ← placeCard initial payer .chest chest
  let (withGear, weaponId) ← placeCard equipped payer .weapon weapon
  let origin := if fromBanished then ZoneKind.banished else .hand
  let (holding, utilityId) ← placeCard withGear payer origin utility
  let (resting, attackId) ← placeCard holding payer origin attack
  let allow (id : ObjId) : ContinuousEffect :=
    { id := id.n, source := id, controller := payer, target := .obj id
      op := .allowBanishedPlay none, duration := .thisTurn, timestamp := ⟨id.n⟩ }
  let ready := if fromBanished then { resting with activeEffects := [allow utilityId, allow attackId] }
    else resting
  let prior ← if nonAttack then runActions ready (play utilityId :: passBoth) else some ready
  let (prepared, playedAttack) ← if strike == .none then some (prior, false) else do
    let start := if strike == .weapon then (⟨.player payer, .attackWeapon weaponId⟩ : Action) else play attackId
    let (paid, events) ← (step 64 prior start).toOption
    let observed := events.any fun
      | .moved old layer (.player player zone) .stack =>
        player == payer && zone == origin && old == attackId && paid.playRollback.isNone &&
          (paid.objectFace? layer).any (cardFaceMatches CardFilter.attackAction)
      | _ => false
    let defending ← runActions paid (passBoth ++ passBoth)
    let dealt ← finishDamage defending
    let closed ← runActions dealt (passBoth ++ passBoth)
    some (closed, observed)
  let requirement := Condition.attackAndNonAttackActionPlayedThisTurn
  let allowed := evalCondition prepared payer source false requirement
  let activate : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let used ← if allowed then runActions prepared [activate] else some prepared
  let result ← if allowed then runActions used passBoth else some used
  let (inChain, defendingChest) ← moveRuleObj equipped source .combatChain
  let (worn, _) := applyEquipmentWear inChain defendingChest
  let (reset, _) ← microStep { prepared with pending := [.endTurnCleanup payer] }
  return playedAttack == (strike == .card) && allowed == (strike == .card && nonAttack) &&
    (legalActions prepared).contains activate == allowed &&
    prepared.attackActionCardsPlayedThisTurn.count payer == (if playedAttack then 1 else 0) &&
    ((used.zone (.player payer .chest)).isEmpty == allowed) &&
    (used.poolOf payer).actionPoints == (prepared.poolOf payer).actionPoints - (if allowed then 1 else 0) &&
    (used.poolOf payer).resources == 3 && (result.poolOf payer).actionPoints == (prepared.poolOf payer).actionPoints &&
    (result.poolOf payer).resources == (if allowed then 5 else 3) &&
    !(evalCondition reset payer source false requirement) && reset.attackActionCardsPlayedThisTurn.isEmpty &&
    (worn.zone (.player payer .chest)) == [defendingChest] &&
    (worn.characteristics defendingChest).any (·.defense == some 0)

#guard [.none, .weapon, .card].all fun strike => [false, true].all fun nonAttack =>
  [false, true].all fun fromBanished => ironweaveScenario strike nonAttack fromBanished == some true


-- MON229 schedules the healing restriction when either damage source
-- connects, even if the attack itself is fully defended.
private def scytheScenario (arcaneLands physicalLands : Bool) (barrier : Bool := false) : Option Bool := do
  let scythe := FabCards.MON.MON_229
  let hood : CardDef :=
    { id := ⟨"simulation-arcane-barrier-head"⟩
      front := { name := "Test arcane barrier", types := [.equipment], subtypes := [.head],
                 keywords := [.arcaneBarrier 1] } }
  let wall : CardDef :=
    { id := ⟨"simulation-arcane-weapon-defender"⟩
      front := { name := "Test physical defender", types := [.action], subtypes := [.attack],
                 defense := some 3 } }
  let (equipped, source) ← placeCard (table [scythe, wall, hood]) payer .weapon scythe
  let (holding, wallId) ← placeInHand equipped opponent wall
  let prepped ← if barrier then
    (placeCard (holding.setPool opponent { resources := 1 }) opponent .head hood).map Prod.fst
    else if arcaneLands then some holding else some (execPrim holding opponent wallId []
      (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane))).1
  let swing : Action := ⟨.player payer, .attackWeapon source⟩
  let attacking ← runActions prepped (swing :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let resolving ← resolveSingleTrigger attacking
  let pinged ← if barrier then do
    let .chooseReplacement chooser .prevention [choice] true :: _ := resolving.pending | none
    runActions resolving [⟨.player chooser, .pickReplacement (if arcaneLands then none else some choice)⟩]
    else some resolving
  let response ← if arcaneLands then resolveSingleTrigger pinged else some pinged
  let defending ← runActions response passBoth
  let blocked ← if physicalLands then some defending
    else runActions defending [⟨.player opponent, .defendCard wallId⟩]
  let damaged ← finishDamage blocked
  let outcome ← damaged.combat.bind CombatChain.activeLink?
  let affected := arcaneLands || physicalLands
  let scheduled ← if physicalLands then resolveSingleTrigger damaged else some damaged
  let (scheduled, _) := execPrim scheduled payer source [] (.destroy .self_)
  let heal (state : GameState) (target : PlayerId) :=
    execPrim state payer source [] (.gainLife (.seated target) (.const 2))
  let healsNow := (heal scheduled opponent).1.lifeOf opponent == scheduled.lifeOf opponent + 2
  let next := { scheduled with
    combat := none, active := some opponent, turn := scheduled.turn + 1
    phase := .startPhase, pending := [.actionPhaseStart opponent] }
  let (started, _) ← microStep next
  let (during, duringEvents, _) := heal started opponent
  let (other, _, _) := heal started payer
  let (ended, _) ← microStep { started with pending := [.endPhaseStart opponent] }
  let after := (heal ended opponent).1
  return pinged.arcaneDamageDealtTo payer opponent == (if arcaneLands then 1 else 0) &&
    pinged.pendingTriggers.length == (if arcaneLands then 1 else 0) &&
    damaged.pendingTriggers.length == (if physicalLands then 1 else 0) &&
    !pinged.hasActionPhaseEffect opponent .cantGainLife && outcome.damageDealt == (if physicalLands then 3 else 0) &&
    linkAttackPower defending link == 3 && (attacking.poolOf payer).resources == 0 && (scheduled.locate source).isNone &&
    scheduled.lifeOf opponent == 20 - (if arcaneLands then 1 else 0) - (if physicalLands then 3 else 0) &&
    healsNow && started.hasActionPhaseEffect opponent .cantGainLife == affected &&
    during.lifeOf opponent == (started.lifeOf opponent + if affected then 0 else 2) &&
    duringEvents.isEmpty == affected && other.lifeOf payer == started.lifeOf payer + 2 &&
    after.lifeOf opponent == ended.lifeOf opponent + 2

#guard [true, false].all fun arcane => [true, false].all fun physical =>
  scytheScenario arcane physical == some true

#guard [true, false].all fun arcane => scytheScenario arcane false true == some true

private def scytheAllyScenario : Option Bool := do
  let scythe := FabCards.MON.MON_229
  let ally := FabCards.MON.MON_220
  let (equipped, source) ← placeCard (table [scythe, ally]) payer .weapon scythe
  let (ready, target) ← placeCard equipped opponent .permanent ally
  let attacking ← runActions ready ([⟨.player payer, .attackWeapon source⟩,
    ⟨.player payer, .pickObjectTarget target⟩] ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let damaged ← runActions attacking (passBoth ++ passBoth)
  let outcome ← damaged.combat.bind CombatChain.activeLink?
  return link.attackRecipient == some (.ally target) && attacking.pendingTriggers.isEmpty &&
    damaged.pendingTriggers.isEmpty && damaged.lifeOf opponent == 20 && outcome.damageDealt == 3

#guard scytheAllyScenario == some true

private def scytheTrapScenario (pay : Bool) : Option Bool := do
  let scythe := FabCards.MON.MON_229
  let trap := FabCards.CRU.CRU_126_R
  let (equipped, source) ← placeCard (table [scythe, trap]) payer .weapon scythe
  let (withTrap, arsenal) ← placeCard equipped opponent .arsenal trap
  let prepped := (execPrim withTrap opponent arsenal []
    (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane))).1
  let boosted := updateSingleObject prepped source (·.addCounterVal .plusOnePower 2)
  let ready := boosted.setPool payer { resources := 4, actionPoints := 1 }
  let attacking ← runActions ready (⟨.player payer, .attackWeapon source⟩ :: passBoth)
  let response ← resolveSingleTrigger attacking
  let defending ← runActions response passBoth
  let reacting ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let placed ← runActions reacting ([⟨.player payer, .pass⟩,
    ⟨.player opponent, .playCard arsenal⟩] ++ passBoth.reverse)
  let choosing ← resolveSingleTrigger placed
  let damaged ← runActions choosing (⟨.player payer, .pickMay pay⟩ :: passBoth)
  let outcome ← damaged.combat.bind CombatChain.activeLink?
  return outcome.damageDealt == 1 && damaged.lifeOf opponent == 19 &&
    damaged.pendingTriggers.length == (if pay then 1 else 0) &&
    damaged.pendingTriggers.all (·.source == source)

#guard [true, false].all fun pay => scytheTrapScenario pay == some true

end FabTest.MonRunebladeArcaneSimulations
