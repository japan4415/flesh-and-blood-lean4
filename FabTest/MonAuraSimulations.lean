module

import FabTest.CruSimulationFixtures
import Fab.Rules.Advanced
import FabCards.MON
meta import FabTest.CruSimulationFixtures
meta import Fab.Rules.Advanced
meta import FabCards.MON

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
private def genesisScenario (light illusionist accept hasCard : Bool) : Option Bool := do
  let ward := FabCards.MON.MON_104
  let permanent := FabCards.MON.MON_006_Y
  let generic := attack "simulation-genesis-draw" 1 false
  let aspects := (if light then [Supertype.talent .light] else []) ++
    (if illusionist then [.class_ .illusionist] else [])
  let offering :=
    { generic with
      id := ⟨"simulation-soul-offering"⟩
      front := { generic.front with supertypes := aspects } }
  let start := (table [ward, generic, offering, permanent]).setPool payer { actionPoints := 1, resources := 4 }
  let (holding, chosen) ← placeCard start payer (if hasCard then .hand else .arsenal) offering
  let (withDeck, drawn) ← placeCard holding payer .deck generic
  let (ready, inHand) ← placeInHand withDeck payer permanent
  let installed ← runActions ready (play payer inHand :: passBoth)
  let [source] := installed.zone (.player payer .permanent) | none
  let opening := { installed with phase := .startPhase, pending := [.startPhaseWork payer] }
  let prompt ← ((advance 64 opening []).toOption).map Prod.fst
  let [trigger] ← some prompt.pendingTriggers | none
  let deciding ← runActions prompt [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩]
  let pick (card : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard card⟩
  let resolved ← if hasCard then runActions deciding ((if accept then [pick (some chosen)] else []) ++ [pick none])
    else some deciding
  let moved := accept && hasCard
  return trigger.source == source && soulCount deciding payer == 0 &&
    (legalActions deciding).contains (pick none) == hasCard &&
    (installed.characteristics source).any (·.keywords.contains .spectra) &&
    soulCount resolved payer == (if moved then 1 else 0) &&
    ownedCardIn resolved payer .soul offering == moved &&
    ownedCardIn resolved payer .hand offering == (hasCard && !accept) &&
    controlledPermanentCount resolved payer ward.id == (if moved && illusionist then 1 else 0) &&
    ownedCardIn resolved payer .hand generic == (moved && light) &&
    (resolved.zone (.player payer .deck)).contains drawn == !(moved && light) &&
    !resolved.chargedThisTurn.contains payer

#guard [true, false].all fun light => [true, false].all fun illusionist =>
  genesisScenario light illusionist true true == some true
#guard genesisScenario true true false true == some true
#guard genesisScenario true true true false == some true

-- MON011 reduces opposing attack action power only during combat participation.
private def parableScenario (controller : PlayerId) : Option Bool := do
  let friendly := controller == payer
  let permanent := FabCards.MON.MON_011_Y
  let strike := attack "simulation-power-reduction-attack" 7 true (if friendly then [.phantasm] else [])
  let block := attack "simulation-power-reduction-block" 6 false
  let base := (table [permanent, strike, block]).setPool payer { resources := 5, actionPoints := 1 }
  let (withAura, spell) ← placeInHand base controller permanent
  let priority ← if friendly then some withAura else runActions withAura [⟨.player payer, .pass⟩]
  let installed ← runActions priority (play controller spell :: (if friendly then passBoth else passBoth.reverse))
  let [source] ← some (installed.zone (.player controller .permanent)) | none
  let (holding, attacker) ← placeInHand installed payer strike
  let (ready, defender) ← placeInHand holding opponent block
  let defending ← if friendly then beginAttack ready attacker else
    runActions ready ([play payer attacker, ⟨.player payer, .pickHeroTarget opponent⟩] ++ passBoth ++ passBoth)
  let blocked ← runActions defending [⟨.player opponent, .defendCard defender⟩]
  let link ← blocked.combat.bind CombatChain.activeLink?
  let [blocker] ← some link.defending | none
  let defenderView ← blocked.characteristics blocker
  let hit ← dealCombat blocked
  let closed := (closeCombatChainStep hit).1
  let [spentBlocker] ← some (closed.zone (.player opponent .graveyard)) | none
  return (ready.characteristics defender).bind (·.power) == some 6 &&
    defenderView.power == some (if friendly then 5 else 6) && defenderView.basePower == some 6 &&
    (installed.characteristics source).any (·.keywords.contains .spectra) &&
    defenderView.defense == some 2 && linkAttackPower blocked link == (if friendly then 7 else 6) &&
    !phantasmTriggered blocked link && hit.lifeOf opponent == (if friendly then 15 else 16) &&
    (closed.characteristics spentBlocker).bind (·.power) == some 6 && closed.combat.isNone

#guard parableScenario payer == some true
#guard parableScenario opponent == some true

private inductive AuraLoss where
  | ownLight | ownUntalented | ownAttack | unrelatedEquipment | token | opponentLight | borrowedLight | ordinaryMove | self
  | concealedBeforeResolution | movedBeforeResolution
  | concealedThenRevealed
deriving DecidableEq

-- MON012 observes destruction of its controller's aura or attack action,
-- including its own destruction. An ordinary move to graveyard is insufficient.
private def retributionScenario (kind : AuraLoss) (target : PlayerId) : Option Bool := do
  let permanent := FabCards.MON.MON_012_Y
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
      front := { name := "Test aura token", types := [.token], subtypes := [.aura], supertypes := [.talent .light] } }
  let subject := match kind with
    | .self => permanent
    | .ownAttack => lightAttack
    | .ownUntalented => untalented
    | .unrelatedEquipment => gear
    | .token => ward
    | _ => light
  let opening := (table [permanent, subject]).setPool payer { resources := 6, actionPoints := 1 }
  let (holding, auraId) ← placeInHand opening payer permanent
  let installed ← runActions holding (play payer auraId :: passBoth)
  let [source] ← some (installed.zone (.player payer .permanent)) | none
  let owner := if kind == .opponentLight || kind == .borrowedLight then opponent else payer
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
      else if kind == .borrowedLight then
        some (updateSingleObject placed id (fun object => { object with controller := payer }), id)
      else some (placed, id)
  let graveyard := Zone.player owner .graveyard
  let effect := if kind == .ordinaryMove then Effect.prim (.moveCard (.declared victim) .graveyard .top false)
    else .prim (.destroy (.declared victim))
  let work := { ready with pending := [.run payer source false [] [effect], .flushTriggers, .priority payer 0] }
  let (lost, events) ← (advance 64 work []).toOption
  let graveId := events.findSome? fun
    | .moved old new _ destination => if old == victim && destination == graveyard then some new else none
    | _ => none
  let expectedDamage := kind != .ordinaryMove && kind != .opponentLight && kind != .unrelatedEquipment
  let expectedSoul := kind == .ownLight || kind == .borrowedLight || kind == .self || kind == .ownAttack
  let resolved ← if expectedDamage then do
    let [trigger] ← some lost.pendingTriggers | none
    let stacked ← runActions lost [⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id (some target)⟩]
    let intervened ← if kind == .concealedBeforeResolution || kind == .concealedThenRevealed then do
      let id ← graveId
      let concealed := concealCards stacked [id]
      if kind == .concealedThenRevealed then
        some (updateSingleObject concealed id (fun object => { object with faceDown := false }))
      else some concealed
      else if kind == .movedBeforeResolution then do
        let id ← graveId
        (moveRuleObj stacked id (.player owner .hand) .top true).map Prod.fst
      else some stacked
    runActions intervened passBoth
    else some lost
  return (lost.locate victim).isNone && graveId.isSome == (kind != .token) &&
    lost.pendingTriggers.length == (if expectedDamage then 1 else 0) &&
    ownedCardIn resolved owner .graveyard subject ==
      (!expectedSoul && kind != .token && kind != .movedBeforeResolution) &&
    ownedCardIn resolved owner .hand subject == (kind == .movedBeforeResolution) &&
    ownedCardIn resolved payer .soul subject == expectedSoul &&
    resolved.lifeOf target == (if expectedDamage then 19 else 20) &&
    resolved.lifeOf (if target == payer then opponent else payer) == 20

#guard retributionScenario .ownLight opponent == some true
#guard retributionScenario .ownUntalented opponent == some true
#guard retributionScenario .ownAttack payer == some true
#guard retributionScenario .unrelatedEquipment opponent == some true
#guard retributionScenario .token opponent == some true
#guard retributionScenario .opponentLight opponent == some true
#guard retributionScenario .borrowedLight opponent == some true
#guard retributionScenario .ordinaryMove opponent == some true
#guard retributionScenario .self payer == some true
#guard retributionScenario .concealedBeforeResolution opponent == some true
#guard retributionScenario .movedBeforeResolution opponent == some true
#guard retributionScenario .concealedThenRevealed opponent == some true

-- Destroying the aura with its own Spectra uses the same destruction observer.
private def retributionSpectraScenario : Option Bool := do
  let permanent := FabCards.MON.MON_012_Y
  let strike := attack "simulation-attack-destroying-retribution" 4 false
  let opening := { (table [permanent, strike]).setPool opponent { resources := 1, actionPoints := 1 } with
    active := some opponent, pending := [.priority opponent 0] }
  let (installed, source) ← placeCard opening payer .permanent permanent
  let (holding, card) ← placeInHand installed opponent strike
  let declared ← runActions holding [play opponent card, ⟨.player opponent, .pickObjectTarget source⟩]
  let [spectra] ← some declared.pendingTriggers | none
  let stacked ← runActions declared [⟨.player opponent, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger spectra.id⟩]
  let waiting ← runActions stacked passBoth.reverse
  let [trigger] ← some waiting.pendingTriggers | none
  let finish ← runActions waiting [⟨.player opponent, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id (some opponent)⟩]
  let resolved ← runActions finish (passBoth.reverse ++ passBoth.reverse)
  return waiting.lifeOf opponent == 20 && resolved.lifeOf opponent == 19 &&
    resolved.lifeOf payer == 20 && ownedCardIn resolved payer .soul permanent &&
    !(ownedCardIn resolved payer .graveyard permanent) && resolved.combat.isNone

#guard retributionSpectraScenario == some true

-- MON013 turns actually dealt damage into one separate life loss and grants Go Again
-- to Illusionist attack actions. The damage source may have left before resolution.
private def wrathScenario (illusionist hit : Bool) (weapon : Bool := false) : Option Bool := do
  let permanent := FabCards.MON.MON_013_Y
  let base := attack "simulation-attack-under-aura" 4 illusionist
  let strike := if weapon then { base with front := { base.front with
    types := [.weapon], subtypes := [.sword, .twoHanded], cost := none, defense := none
    abilities := [.activated .action true {} [] none false { body := .prim .weaponAttack }] } }
    else base
  let opening := (table [permanent, strike]).setPool payer { resources := 5, actionPoints := 1 }
  let (holding, auraId) ← placeInHand opening payer permanent
  let installed ← runActions holding (play payer auraId :: passBoth)
  let [source] ← some (installed.zone (.player payer .permanent)) | none
  let (ready, attacker) ← placeCard installed payer (if weapon then .weapon else .hand) strike
  let action := if weapon then ⟨.player payer, .attackWeapon attacker⟩ else play payer attacker
  let defending ← runActions ready (action :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let blocking := if hit then defending else
    (execPrim defending opponent live [] (.preventDamageOnce .controller (.const 4))).1
  let settled ← dealCombat blocking
  let afterLoss ← if hit then resolveSingleTrigger settled else some settled
  let finished ← runActions afterLoss passBoth
  let closed := (closeCombatChainStep finished).1
  let spell (controller : PlayerId) (src : ObjId) (damage : Prim) := do
    ((advance 64 { closed with pending :=
      [.run controller src false [] [.prim damage], .flushTriggers, .priority payer 0] } []).toOption).map Prod.fst
  let arcane ← spell payer live (.dealDamage .arcane (.seated opponent) (.const 3))
  let afterArcane ← resolveSingleTrigger arcane
  let other ← spell opponent live (.dealDamage .arcane (.seated payer) (.const 3))
  let own ← spell payer source (.dealDamage .arcane (.seated payer) (.const 3))
  let both ← spell payer source (.dealArcaneDamageToPair (.seated payer) (.seated opponent) 2)
  let afterBoth ← resolveSingleTrigger both
  let getsGoAgain := illusionist && !weapon
  return settled.lifeOf opponent == (if hit then 16 else 20) &&
    settled.pendingTriggers.length == (if hit then 1 else 0) && afterLoss.pendingTriggers.isEmpty &&
    finished.lifeOf opponent == (if hit then 15 else 20) &&
    linkHasKeyword defending link .goAgain == getsGoAgain &&
    (finished.poolOf payer).actionPoints == (if getsGoAgain then 1 else 0) &&
    (closed.obj? live).isNone && arcane.lifeOf opponent == finished.lifeOf opponent - 3 &&
    afterArcane.lifeOf opponent == finished.lifeOf opponent - 4 && afterArcane.pendingTriggers.isEmpty &&
    afterBoth.lifeOf opponent == finished.lifeOf opponent - 3 && afterBoth.lifeOf payer == 18 &&
    other.lifeOf payer == 17 && own.lifeOf payer == 17 && other.pendingTriggers.isEmpty && own.pendingTriggers.isEmpty

#guard wrathScenario true true == some true
#guard wrathScenario true false == some true
#guard wrathScenario false true == some true
#guard wrathScenario true true true == some true

-- MON001 and MON002 choose a soul card as an activation cost on either player's turn.
private def activateWithSoul (state : GameState) (hero costCard : ObjId) : Option GameState := do
  runActions state [⟨.player payer, .activateAbility hero 0 none⟩,
    ⟨.player payer, .pickShuffleCard (some costCard)⟩, ⟨.player payer, .pickShuffleCard none⟩]

private def soulActivationScenario (hero : CardDef) (startingLife : Int) (young : Bool) : Option Bool := do
  let ward := FabCards.MON.MON_104
  let firstCost := attack "simulation-first-soul-cost" 2 true
  let secondCost := attack "simulation-second-soul-cost" 3 true
  let base := (table [hero, ward, firstCost, secondCost]).setLife payer startingLife
  let defensive := { base.setPool payer { resources := 4 } with active := some opponent }
  let (seated, source) ← placeCard defensive payer .hero hero
  let (first, firstId) ← placeCard seated payer .soul firstCost
  let (second, secondId) ← placeCard first payer .soul secondCost
  let (holding, handId) ← placeInHand second payer firstCost
  let (ready, opponentSoul) ← placeCard holding opponent .soul secondCost
  let use : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let selecting ← runActions ready [use]
  let reserved ← runActions selecting [⟨.player payer, .pickShuffleCard (some firstId)⟩]
  let paid ← activateWithSoul ready source firstId
  let resolved ← runActions paid passBoth
  let absorbed := (applyDamageWithPrevention resolved payer .arcane 1).1
  let repeated := { resolved with pending := [.priority payer 0] }
  let cleanup ← (microStep { resolved with pending := [.endTurnCleanup opponent] }).map Prod.fst
  let nextTurn := { cleanup.setPool payer { resources := 2, actionPoints := 1 } with
    active := some payer, turn := resolved.turn + 1, pending := [.priority payer 0] }
  let again ← activateWithSoul nextTurn source secondId
  let finished ← runActions again passBoth
  let count (state : GameState) := controlledPermanentCount state payer ward.id
  return hero.isYoungHero == young && hero.front.life == some startingLife && paid.lifeOf payer == startingLife &&
    (legalActions ready).contains use &&
    !(legalActions selecting).contains ⟨.player payer, .pickShuffleCard none⟩ &&
    reserved.zone (.player payer .soul) == ready.zone (.player payer .soul) &&
    (reserved.poolOf payer).resources == 4 &&
    (activateWithSoul ready source handId).isNone &&
    (activateWithSoul ready source opponentSoul).isNone &&
    (activateWithSoul (ready.setPool payer {}) source firstId).isNone &&
    (paid.poolOf payer).resources == 2 && paid.zone (.player payer .soul) == [secondId] &&
    ownedCardIn paid payer .banished firstCost && count paid == 0 && count resolved == 1 &&
    count absorbed == 0 && absorbed.lifeOf payer == startingLife &&
    (activateWithSoul repeated source secondId).isNone &&
    finished.zone (.player payer .soul) == [] && ownedCardIn finished payer .banished secondCost &&
    count finished == 2 && (finished.poolOf payer).resources == 0 &&
    (finished.poolOf payer).actionPoints == 1

#guard soulActivationScenario FabCards.MON.MON_001 40 false == some true
#guard soulActivationScenario FabCards.MON.MON_002 20 true == some true

end FabTest.MonAuraSimulations
