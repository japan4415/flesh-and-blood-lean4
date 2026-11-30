module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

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

private def runEffect (state : GameState) (controller : PlayerId) (source : ObjId) (effects : List Effect) :
    Option (GameState × List Event) :=
  (advance 64 { state with pending := .run controller source false [] effects :: state.pending } []).toOption

-- MON231 declares X and its damage recipient before it resolves. Stage
-- the revealed selection with the ordinary bounded card-choice frame.
private def sonataScenario (x want : Nat) (targetSelf short : Bool) : Option Bool := do
  let spec : EffectDef :=
    { body := .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 0)), targets := [{ kind := .hero }] }
  let spell : CardDef :=
    { id := ⟨"simulation-scaled-revealed-pairs"⟩
      front := { name := "Test variable-cost spell", types := [.action], defense := some 2,
                 xCostFactor := 2, cost := some { actionPoints := 1 }, keywords := [.goAgain],
                 playEffect := some spec } }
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
  let ordered := if short then [attack, action] else [attack, action, instant, attack, action, attack, action]
  let ready ← ordered.reverse.foldlM (fun state defn =>
    (placeCard state payer .deck defn).map Prod.fst) held
  let announced ← runActions ready [play card, ⟨.player payer, .pickHeroTarget target⟩]
  let pickX (amount : Nat) : Action := ⟨.player payer, .pickVariableResources (some amount)⟩
  let paid ← runActions announced [pickX x]
  let [layer] ← some (paid.zone .stack) | none
  let layerInfo ← paid.layerMeta.get? layer.n
  let value ← layerInfo.variableResources
  let (halfPassed, _) ← applyFrame paid ⟨.player payer, .pass⟩
  let (waiting, _) ← applyFrame halfPassed ⟨.player opponent, .pass⟩
  let .resolveStack :: afterLayer := waiting.pending | none
  let deck := Zone.player payer .deck
  let viewed := (waiting.zone deck).take (value + 3)
  let attackFilter := CardFilter.attackAction
  let actionFilter := { CardFilter.any with types := [.action], excludeSubtypes := [.attack] }
  let matching := viewed.filter fun id => (waiting.objectFace? id).any (cardFaceMatches attackFilter)
  let bound := viewed.countP fun id => (waiting.objectFace? id).any (cardFaceMatches actionFilter)
  let search : DeckSearchChoice :=
    { destination := .player payer .hand, reveal := false, mayFail := true, shuffleAfter := false
      searchesDeck := false }
  let select := Frame.chooseShuffleCards payer (min matching.length bound) matching [] false (some search)
  let staged := { waiting with pending := [select] }
  let report := Effect.bindRevealTopCount .controller (value + 3) actionFilter ⟨0⟩ .nop
  let (viewReady, revealEvents) ← runEffect staged payer layer [report]
  let revealIds := revealEvents.filterMap fun
    | .revealed player object _ => if player == payer then some object else none
    | _ => none
  let take := min want (min matching.length bound)
  let pick (id : ObjId) : Action := ⟨.player payer, .pickShuffleCard (some id)⟩
  let chosen ← runActions viewReady ((matching.take take).map pick)
  let confirm : Action := ⟨.player payer, .pickShuffleCard none⟩
  let (moved, moveEvents) ← (step 64 chosen confirm).toOption
  let toHand := moveEvents.countP fun
    | .moved _ _ (.player owner .deck) (.player recipient .hand) => owner == payer && recipient == payer
    | _ => false
  let effects : List Effect :=
    [.prim (.dealDamage .arcane (.seated (layerInfo.heroTarget.getD payer)) (.const toHand)),
     .prim (.shuffleZone .controller .deck), .prim (.banish .self_ false)]
  let finishing := { moved with pending := .finishResolve layer :: afterLayer }
  let (shuffling, _) ← runEffect finishing payer layer effects
  let reorder : Action := ⟨.chance, .shuffleOrder (shuffling.zone deck).reverse⟩
  let resolved ← runActions shuffling [reorder]
  let expectedBound : Nat := if short || x == 0 || x == 1 then 1 else 2
  return value == x && layerInfo.heroTarget == some target && !(legalActions announced).contains (pickX 4) &&
    (paid.poolOf payer).resources == 6 - 2 * x &&
    (paid.poolOf payer).actionPoints == 0 && revealIds == viewed &&
    viewed.length == min ordered.length (x + 3) && bound == expectedBound &&
    (viewed.filter (fun id => !matching.contains id)).all (fun id => !(legalActions viewReady).contains (pick id)) &&
    ((waiting.zone deck).drop (x + 3)).all (fun id => !(legalActions viewReady).contains (pick id)) &&
    toHand == take && (moved.zone (.player payer .hand)).length == take &&
    (shuffling.zone .stack) == [layer] && (resolved.zone .stack).isEmpty &&
    resolved.zone deck == (shuffling.zone deck).reverse &&
    resolved.arcaneDamageDealtTo payer target == take &&
    resolved.lifeOf target == 20 - take && (resolved.poolOf payer).actionPoints == 1 &&
    (resolved.zone (.player payer .banished)).length == 1 &&
    (resolved.zone (.player payer .graveyard)).isEmpty

#guard [0, 1, 2, 3].all fun x => [0, 1, 2, 3].all fun want =>
  [true, false].all fun self => [true, false].all fun short =>
    sonataScenario x want self short == some true


private inductive PriorStrike where
  | none | weapon | card
  deriving BEq

-- MON230 pays the demolition cost only after both kinds of action card
-- have been played. A weapon attack alone does not meet that prerequisite.
private def ironweaveScenario (strike : PriorStrike) (nonAttack fromBanished : Bool) : Option Bool := do
  let chest : CardDef :=
    { id := ⟨"simulation-resource-refund-equipment"⟩
      front := { name := "Test Runeblade chest", types := [.equipment], subtypes := [.chest],
                 defense := some 1, keywords := [.battleworn]
                 abilities := [.activated .action false {} [{ cost := .destroySelf }]
                   (some .attackAndNonAttackActionPlayedThisTurn) true
                   { body := .prim (.gainResource .controller (.const 2)) }] } }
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
private def scytheScenario (arcaneLands physicalLands : Bool) : Option Bool := do
  let scythe : CardDef :=
    { id := ⟨"simulation-next-phase-no-healing-weapon"⟩
      front := { name := "Test arcane scythe", types := [.weapon], subtypes := [.scythe, .twoHanded],
                 power := some 3, abilities := [.activated .action true { resources := 3 } [] none false
                   { body := .prim .weaponAttack }] } }
  let wall : CardDef :=
    { id := ⟨"simulation-arcane-weapon-defender"⟩
      front := { name := "Test physical defender", types := [.action], subtypes := [.attack],
                 defense := some 3 } }
  let (equipped, source) ← placeCard (table [scythe, wall]) payer .weapon scythe
  let (holding, wallId) ← placeInHand equipped opponent wall
  let prepped := if arcaneLands then holding else (execPrim holding opponent wallId []
    (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane))).1
  let swing : Action := ⟨.player payer, .attackWeapon source⟩
  let attacking ← runActions prepped (swing :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let arcane := Effect.prim (.dealDamage .arcane (.seated link.defender) (.const 1))
  let (pinged, events) ← runEffect attacking payer source [arcane]
  let defending ← runActions pinged passBoth
  let blocked ← if physicalLands then some defending
    else runActions defending [⟨.player opponent, .defendCard wallId⟩]
  let damaged ← finishDamage blocked
  let outcome ← damaged.combat.bind CombatChain.activeLink?
  let dealtArcane := events.contains (.damageDealt opponent .arcane 1)
  let affected := dealtArcane || outcome.damageDealt > 0
  let restriction := Effect.grant (.hero (.seated opponent)) .cantGainLife .nextActionPhase
  let (scheduled, _) ← if affected then runEffect damaged payer source [restriction] else some (damaged, [])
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
  return dealtArcane == arcaneLands && outcome.damageDealt == (if physicalLands then 3 else 0) &&
    linkAttackPower defending link == 3 && (attacking.poolOf payer).resources == 0 &&
    scheduled.lifeOf opponent == 20 - (if arcaneLands then 1 else 0) - (if physicalLands then 3 else 0) &&
    healsNow && started.hasActionPhaseEffect opponent .cantGainLife == affected &&
    during.lifeOf opponent == (started.lifeOf opponent + if affected then 0 else 2) &&
    duringEvents.isEmpty == affected && other.lifeOf payer == started.lifeOf payer + 2 &&
    after.lifeOf opponent == ended.lifeOf opponent + 2

#guard [true, false].all fun arcane => [true, false].all fun physical =>
  scytheScenario arcane physical == some true

end FabTest.MonRunebladeArcaneSimulations
