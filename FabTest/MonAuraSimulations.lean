module

import FabTest.CruSimulationFixtures
import Fab.Rules.Advanced
meta import FabTest.CruSimulationFixtures
meta import Fab.Rules.Advanced

/-! # Monarch Spectra aura rule simulations -/

namespace FabTest.MonAuraSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) : GameState :=
  let base : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 2, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (((base.setLife payer 20).setLife opponent 20).setPool payer
    { actionPoints := 1, resources := 3 }).setPool opponent { resources := 6 }

private def aura (name : String) (cost : Nat) (abilities : List Ability := []) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.instant], subtypes := [.aura], keywords := [.spectra]
               supertypes := [.talent .light, .class_ .illusionist]
               cost := some { resources := cost }, abilities } }

private def attack (name : String) (power : Int) (illusionist : Bool)
    (keywords : List KeywordInst := []) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some 2
               supertypes := [.class_ (if illusionist then .illusionist else .brute)]
               cost := some { actionPoints := 1, resources := 1 }, keywords } }

private def play (p : PlayerId) (id : ObjId) : Action := ⟨.player p, .playCard id⟩

private def beginAttack (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (play payer id :: (passBoth ++ passBoth))

private def dealCombat (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def ownedCardIn (s : GameState) (p : PlayerId) (zone : ZoneKind) (card : CardDef) : Bool :=
  (s.zone (.player p zone)).any fun id => (s.cardDefOf? id).any (·.id == card.id)

-- Spectra is selected when the attack is announced. An aura installed after
-- that announcement does not change the attack's recipient.
private def sentinelScenario (installedBefore : Bool) : Option Bool := do
  let guard := aura "simulation-forced-spectra-target" 6
  let strike := attack "simulation-attack-at-aura" 4 true [.goAgain]
  let (holding, strikeId) ← placeInHand (table [guard, strike]) payer strike
  let (ready, guardId) ← placeCard holding opponent (if installedBefore then .permanent else .hand) guard
  let declared ← runActions ready [play payer strikeId]
  let (withAura, finished) ← if installedBefore then do
    let selected ← runActions declared [⟨.player payer, .pickObjectTarget guardId⟩]
    let [trigger] := selected.pendingTriggers | none
    let stacked ← runActions selected [⟨.player payer, .pickTriggerStart opponent⟩,
      ⟨.player opponent, .pickTrigger trigger.id⟩]
    let settled ← runActions stacked (passBoth ++ passBoth)
    some (selected, settled)
  else do
    let flashed ← runActions declared [⟨.player payer, .pass⟩, play opponent guardId,
      ⟨.player opponent, .pass⟩, ⟨.player payer, .pass⟩]
    let defending ← runActions flashed (passBoth ++ passBoth)
    let damaged ← dealCombat defending
    let settled ← runActions damaged passBoth
    some (flashed, settled)
  return ownedCardIn withAura opponent .permanent guard && (finished.poolOf payer).resources == 2 &&
    (finished.poolOf payer).actionPoints == (if installedBefore then 0 else 1) &&
    finished.lifeOf opponent == (if installedBefore then 20 else 16) &&
    finished.combat.isNone == installedBefore &&
    ownedCardIn finished opponent .graveyard guard == installedBefore &&
    ownedCardIn finished opponent .permanent guard == !installedBefore

#guard sentinelScenario true == some true
#guard sentinelScenario false == some true

-- MON006 independently checks the moved card's talent and class. Movement
-- into Soul here is an optional effect and does not satisfy Charge.
private def genesisScenario (light illusionist accept : Bool) : Option Bool := do
  let ward : CardDef :=
    { id := ⟨"simulation-genesis-ward"⟩
      front := { name := "Test ward", types := [.token], subtypes := [.aura], keywords := [.ward 1] } }
  let generic := attack "simulation-genesis-draw" 1 false
  let aspects := (if light then [Supertype.talent .light] else []) ++
    (if illusionist then [.class_ .illusionist] else [])
  let offering :=
    { generic with
      id := ⟨"simulation-soul-offering"⟩
      front := { generic.front with supertypes := aspects } }
  let (holding, chosen) ← placeInHand (table [ward, generic, offering]) payer offering
  let (withDeck, drawn) ← placeCard holding payer .deck generic
  let face ← withDeck.objectFace? chosen
  let rewards :=
    (if face.supertypes.contains (.class_ .illusionist) then
      [Effect.prim (.createToken .controller ward.id 1)] else []) ++
    (if face.supertypes.contains (.talent .light) then [.prim (.draw .controller (.const 1))] else [])
  let offer := Effect.may (.prim (.moveCard (.declared chosen) .soul .bottom false)) (.seqL rewards)
  let permanent := aura "simulation-soul-offering-aura" 4
    [.triggered .onStartOfTurn false none none { body := offer }]
  let db := ⟨permanent :: withDeck.cards.cards⟩
  let (ready, source) ← placeCard { withDeck with cards := db } payer .permanent permanent
  let opening := { ready with phase := .startPhase, pending := [.startPhaseWork payer] }
  let prompt ← ((advance 64 opening []).toOption).map Prod.fst
  let [trigger] ← some prompt.pendingTriggers | none
  let deciding ← runActions prompt [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩]
  let resolved ← runActions deciding [⟨.player payer, .pickMay accept⟩]
  return trigger.source == source && soulCount deciding payer == 0 &&
    soulCount resolved payer == (if accept then 1 else 0) &&
    ownedCardIn resolved payer .soul offering == accept &&
    ownedCardIn resolved payer .hand offering == !accept &&
    controlledPermanentCount resolved payer ward.id == (if accept && illusionist then 1 else 0) &&
    ownedCardIn resolved payer .hand generic == (accept && light) &&
    (resolved.zone (.player payer .deck)).contains drawn == !(accept && light) &&
    !resolved.chargedThisTurn.contains payer

#guard genesisScenario false false true == some true
#guard genesisScenario true false true == some true
#guard genesisScenario false true true == some true
#guard genesisScenario true true true == some true
#guard genesisScenario true true false == some true

-- MON011 changes the effective power of opposing attack action cards only
-- while attacking or defending. Supply that aura scope to the layer evaluator.
private def applyParable (s : GameState) (source : ObjId) (controller : PlayerId)
    (link : ChainLink) : GameState :=
  let targets := (link.attack.toList ++ link.defending).filter fun id =>
    (s.characteristics id).any fun card =>
      card.controller != controller && card.types.contains .action && card.subtypes.contains .attack
  let debuff : ContinuousEffect :=
    { id := s.nextTimestamp, source, controller, target := .objects targets, op := .subPower 1
      duration := .whileSourceInArena, timestamp := ⟨s.nextTimestamp⟩ }
  { s with activeEffects := debuff :: s.activeEffects, nextTimestamp := s.nextTimestamp + 1 }

private def parableScenario (controller : PlayerId) : Option Bool := do
  let friendly := controller == payer
  let permanent := aura "simulation-power-reducing-aura" 4
  let strike := attack "simulation-power-reduction-attack" 7 true (if friendly then [.phantasm] else [])
  let block := attack "simulation-power-reduction-block" 6 false
  let (installed, source) ← placeCard (table [permanent, strike, block]) controller .permanent permanent
  let (holding, attacker) ← placeInHand installed payer strike
  let (ready, defender) ← placeInHand holding opponent block
  let defending ← if friendly then beginAttack ready attacker else
    runActions ready ([play payer attacker, ⟨.player payer, .pickHeroTarget opponent⟩] ++ passBoth ++ passBoth)
  let blocked ← runActions defending [⟨.player opponent, .defendCard defender⟩]
  let link ← blocked.combat.bind CombatChain.activeLink?
  let [blocker] ← some link.defending | none
  let adjusted := applyParable blocked source controller link
  let defenderView ← adjusted.characteristics blocker
  let hit ← dealCombat adjusted
  let closed := (closeCombatChainStep hit).1
  let [spentBlocker] ← some (closed.zone (.player opponent .graveyard)) | none
  return (ready.characteristics defender).bind (·.power) == some 6 &&
    defenderView.power == some (if friendly then 5 else 6) && defenderView.basePower == some 6 &&
    defenderView.defense == some 2 && linkAttackPower adjusted link == (if friendly then 7 else 6) &&
    !phantasmTriggered adjusted link && hit.lifeOf opponent == (if friendly then 15 else 16) &&
    (closed.characteristics spentBlocker).bind (·.power) == some 6 && closed.combat.isNone

#guard parableScenario payer == some true
#guard parableScenario opponent == some true

private inductive AuraLoss where
  | ownLight | ownUntalented | ownAttack | unrelatedEquipment | token | opponentLight | ordinaryMove | self
deriving DecidableEq

-- MON012 observes destruction of its controller's aura or attack action,
-- including its own destruction. An ordinary move to graveyard is insufficient.
private def retributionScenario (kind : AuraLoss) (target : PlayerId) : Option Bool := do
  let permanent := aura "simulation-observing-aura" 4
  let light := aura "simulation-destroyed-physical-aura" 0
  let untalented := { light with front := { light.front with supertypes := [.class_ .illusionist] } }
  let plainAttack := attack "simulation-destroyed-attack-action" 4 true
  let lightAttack := { plainAttack with front := { plainAttack.front with supertypes := [.talent .light] } }
  let gear : CardDef :=
    { id := ⟨"simulation-destroyed-light-equipment"⟩
      front := { name := "Test light gear", types := [.equipment], subtypes := [.head]
                 supertypes := [.talent .light] } }
  let ward : CardDef :=
    { id := ⟨"simulation-destroyed-token-aura"⟩
      front := { name := "Test aura token", types := [.token], subtypes := [.aura] } }
  let subject := match kind with
    | .self => permanent
    | .ownAttack => lightAttack
    | .ownUntalented => untalented
    | .unrelatedEquipment => gear
    | .token => ward
    | _ => light
  let (installed, source) ← placeCard (table [permanent, subject]) payer .permanent permanent
  let owner := if kind == .opponentLight then opponent else payer
  let (ready, victim) ← if kind == .self then some (installed, source)
    else if kind == .token then do
      let created := (execPrim installed payer source [] (.createToken .controller ward.id 1)).1
      let id ← (created.zone (.player payer .permanent)).find? (· != source)
      some (created, id)
    else do
      let zone := if kind == .unrelatedEquipment then .head else
        if kind == .ownAttack then .hand else .permanent
      let (placed, id) ← placeCard installed owner zone subject
      if kind == .ownAttack then do
        let defending ← beginAttack placed id
        let live ← (defending.combat.bind CombatChain.activeLink?).bind (·.attack)
        some (defending, live)
      else some (placed, id)
  let before ← ready.characteristics victim
  let graveyard := Zone.player owner .graveyard
  let (lost, graveId) ← if kind == .ordinaryMove then do
    let (moved, id) ← moveRuleObj ready victim graveyard .top false
    some (moved, some id)
    else
      let (destroyed, events) := if kind == .self then applySpectraClose ready victim
        else destroyObjToGraveyard ready victim
      let moved := events.findSome? fun
        | .moved old new _ destination => if old == victim && destination == graveyard then some new else none
        | _ => none
      some (destroyed, moved)
  let triggers := kind != .ordinaryMove && before.controller == payer &&
    (before.subtypes.contains .aura || (before.types.contains .action && before.subtypes.contains .attack))
  let toSoul := triggers && before.supertypes.contains (.talent .light) && graveId.isSome
  let resolved ← if triggers then do
    let damage := Effect.prim (.dealDamage .arcane (.seated target) (.const 1))
    let recovery := if toSoul then graveId.toList.map fun id =>
        Effect.prim (.moveCard (.declared id) .soul .bottom false) else []
    let work := { lost with pending := [.run payer source false [] (damage :: recovery)] }
    ((advance 64 work []).toOption).map Prod.fst
    else some lost
  let expectedDamage := kind != .ordinaryMove && kind != .opponentLight && kind != .unrelatedEquipment
  let expectedSoul := kind == .ownLight || kind == .self || kind == .ownAttack
  return (lost.locate victim).isNone && graveId.isSome == (kind != .token) &&
    ownedCardIn resolved owner .graveyard subject == (!expectedSoul && kind != .token) &&
    ownedCardIn resolved payer .soul subject == expectedSoul &&
    resolved.lifeOf target == (if expectedDamage then 19 else 20) &&
    resolved.lifeOf (if target == payer then opponent else payer) == 20

#guard retributionScenario .ownLight opponent == some true
#guard retributionScenario .ownUntalented opponent == some true
#guard retributionScenario .ownAttack payer == some true
#guard retributionScenario .unrelatedEquipment opponent == some true
#guard retributionScenario .token opponent == some true
#guard retributionScenario .opponentLight opponent == some true
#guard retributionScenario .ordinaryMove opponent == some true
#guard retributionScenario .self payer == some true

-- MON013 turns actually dealt damage into one separate life loss, and grants
-- Go Again to Illusionist attack actions. Lost life does not feed back as damage.
private def wrathLoss (state : GameState) (source : ObjId) (actor : PlayerId)
    (events : List Event) : GameState × List Event :=
  let hurt := events.any fun
    | .damageDealt player _ amount => player == opponent && amount > 0
    | _ => false
  if actor == payer && hurt && state.result.isNone &&
      state.locate source == some (.player payer .permanent) then
    let (lost, logged, _) := execPrim state payer source [] (.loseLife .opposingHero (.const 1))
    (lost, logged)
  else (state, [])

private def wrathScenario (illusionist hit : Bool) : Option Bool := do
  let permanent := aura "simulation-damage-watching-aura" 4
  let strike := attack "simulation-attack-under-aura" 4 illusionist
  let (installed, source) ← placeCard (table [permanent, strike]) payer .permanent permanent
  let (ready, attacker) ← placeInHand installed payer strike
  let defending ← beginAttack ready attacker
  let live ← (defending.combat.bind CombatChain.activeLink?).bind (·.attack)
  let granted := if (defending.characteristics live).any (·.supertypes.contains (.class_ .illusionist)) then
    applyChainLinkMod defending payer source [] (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink
    else defending
  let (blocking, _, _) := if hit then (granted, [], []) else
    execPrim granted opponent live [] (.preventDamageOnce .controller (.const 4))
  let done ← runActions blocking (⟨.player opponent, .defendDone⟩ :: passBoth)
  let (damaged, events) ← (step 64 done ⟨.player payer, .pass⟩).toOption
  let (settled, damagedEvents) ← (step 64 damaged ⟨.player opponent, .pass⟩).toOption
  let (charged, lifeEvents) := wrathLoss settled source payer (events ++ damagedEvents)
  let (afterLoss, repeated) := wrathLoss charged source payer lifeEvents
  let finished ← runActions afterLoss passBoth
  let (arcane, arcaneEvents) := applyDamageWithPrevention finished opponent .arcane 3 (some (payer, live))
  let (afterArcane, _) := wrathLoss arcane source payer arcaneEvents
  let (other, _) := wrathLoss arcane source opponent arcaneEvents
  return settled.lifeOf opponent == (if hit then 16 else 20) &&
    finished.lifeOf opponent == (if hit then 15 else 20) && repeated.isEmpty &&
    (finished.poolOf payer).actionPoints == (if illusionist then 1 else 0) &&
    afterArcane.lifeOf opponent == finished.lifeOf opponent - 4 && other.lifeOf opponent == arcane.lifeOf opponent

#guard wrathScenario true true == some true
#guard wrathScenario true false == some true
#guard wrathScenario false true == some true

-- MON001 and MON002 have the same once-per-turn instant with different
-- starting life totals. Stage the chosen Soul payment before priority returns.
private def activateWithSoul (state : GameState) (hero costCard : ObjId) : Option GameState := do
  let use : Action := ⟨.player payer, .activateAbility hero 0 none⟩
  if state.locate costCard != some (.player payer .soul) || !(legalActions state).contains use then none
  else do
    let paid ← runActions state [use]
    let (banished, _, _) ← banishOne paid costCard false
    return banished

private def soulActivationScenario (startingLife : Int) (young : Bool) : Option Bool := do
  let ward : CardDef :=
    { id := ⟨"simulation-hero-produced-ward"⟩
      front := { name := "Test ward", types := [.token], subtypes := [.aura] } }
  let hero : CardDef :=
    { id := ⟨"simulation-hero-with-soul-cost"⟩
      front := { name := "Test hero", types := [.hero], subtypes := if young then [.young] else []
                 supertypes := [.talent .light, .class_ .illusionist], life := some startingLife
                 abilities := [.activated .instant true { resources := 2 } [] none false
                   { body := .prim (.createToken .controller ward.id 1) }] } }
  let firstCost := attack "simulation-first-soul-cost" 2 true
  let secondCost := attack "simulation-second-soul-cost" 3 true
  let base := (table [hero, ward, firstCost, secondCost]).setLife payer startingLife
  let defensive := { base.setPool payer { resources := 4 } with active := some opponent }
  let (seated, source) ← placeCard defensive payer .hero hero
  let (first, firstId) ← placeCard seated payer .soul firstCost
  let (second, secondId) ← placeCard first payer .soul secondCost
  let (ready, handId) ← placeInHand second payer firstCost
  let paid ← activateWithSoul ready source firstId
  let resolved ← runActions paid passBoth
  let repeated := { resolved with pending := [.priority payer 0] }
  let cleanup ← (microStep { resolved with pending := [.endTurnCleanup opponent] }).map Prod.fst
  let nextTurn := { cleanup.setPool payer { resources := 2, actionPoints := 1 } with
    active := some payer, turn := resolved.turn + 1, pending := [.priority payer 0] }
  let again ← activateWithSoul nextTurn source secondId
  let finished ← runActions again passBoth
  let count (state : GameState) := controlledPermanentCount state payer ward.id
  return hero.isYoungHero == young && paid.lifeOf payer == startingLife &&
    (activateWithSoul ready source handId).isNone &&
    (activateWithSoul (ready.setPool payer {}) source firstId).isNone &&
    (paid.poolOf payer).resources == 2 && paid.zone (.player payer .soul) == [secondId] &&
    ownedCardIn paid payer .banished firstCost && count paid == 0 && count resolved == 1 &&
    (activateWithSoul repeated source secondId).isNone &&
    finished.zone (.player payer .soul) == [] && ownedCardIn finished payer .banished secondCost &&
    count finished == 2 && (finished.poolOf payer).resources == 0 &&
    (finished.poolOf payer).actionPoints == 1

#guard soulActivationScenario 40 false == some true
#guard soulActivationScenario 20 true == some true

end FabTest.MonAuraSimulations
