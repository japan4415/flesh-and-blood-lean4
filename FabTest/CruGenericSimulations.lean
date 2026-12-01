module

import FabTest.CruSimulationFixtures
import FabCards.ThroughCru
import FabCards.MON
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughCru
meta import FabCards.MON

/-! # Crucible of War Generic rule simulations -/

namespace FabTest.CruGenericSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.CRU

private def table (cards : List CardDef) : GameState :=
  let base : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((base.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 6 }

private def attackFixture (name : String) (power : Int) (cost : Nat) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], supertypes := [.generic]
               power := some power, defense := some 3
               cost := some { actionPoints := 1, resources := cost } } }

private def startAttack (state : GameState) (id : ObjId) : Option GameState :=
  runActions state (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))

private def dealCombatDamage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

-- CRU177 records rust as part of a successful attack activation and checks
-- the threshold only at the controller's end phase (CR 4.4, 5.2, 8.3.1).
private def rustWeaponScenario (initial : Nat) : Option Bool := do
  let rust := CounterKind.named "rust"
  let sword := CRU_177
  let pitch := CRU_137_B
  let (equipped, id) ← placeCard (table [sword, pitch]) payer .weapon sword
  let ready := updateSingleObject equipped id (·.addCounterVal rust initial)
  let swing : Action := ⟨.player payer, .attackWeapon id⟩
  let rusted ← runActions ready [swing]
  let defending ← runActions rusted (passBoth ++ passBoth)
  let damaging ← dealCombatDamage defending
  let finished ← runActions damaging passBoth
  let link ← finished.combat.bind CombatChain.activeLink?
  let closed := (closeCombatChainStep finished).1
  let endPhase (state : GameState) (player : PlayerId) :=
    ((advance 64 (beginEndPhase { state with active := some player } player []) []).toOption).map Prod.fst
  let other ← endPhase closed opponent
  let own ← endPhase closed payer
  let shouldBreak := initial + 1 >= 3
  let resolved ← if shouldBreak then do
    let [trigger] ← some own.pendingTriggers | none
    runActions own [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
    else some own
  let replenished := finished.setPool payer { actionPoints := 1, resources := 2 }
  let withoutResources := ready.setPool payer { actionPoints := 1 }
  let (withPitch, pitchId) ← placeInHand withoutResources payer pitch
  let cancelled ← runActions withPitch [swing, ⟨.player payer, .cancelPlay⟩]
  return (rusted.obj? id).any (fun obj => obj.counterCount rust == initial + 1) &&
    (cancelled.obj? id).any (fun obj => obj.counterCount rust == initial) &&
    cancelled.activatedThisTurn.isEmpty && (cancelled.zone (.player payer .hand)).contains pitchId &&
    (closed.zone (.player payer .weapon)).contains id &&
    other.pendingTriggers.isEmpty && own.pendingTriggers.length == (if shouldBreak then 1 else 0) &&
    (resolved.zone (.player payer .weapon)).isEmpty == shouldBreak &&
    (finished.poolOf payer).resources == 4 && link.damageDealt == 4 &&
    !(canAttackWithWeapon replenished payer id)

#guard rustWeaponScenario 1 == some true
#guard rustWeaponScenario 2 == some true
#guard rustWeaponScenario 3 == some true

-- CRU179 substitutes every die in an effect's roll, then supplies the
-- replacement results to the effect's controller (CR 6.4, 8.5).
private def replaceDice (state : GameState) (gear : ObjId) (fromEffect accept : Bool)
    (rolled replacement : List Nat) : Option (GameState × List Nat) :=
  if !fromEffect || !accept then some (state, rolled)
  else if !(state.locate gear).any (·.isArena) || rolled.isEmpty ||
      rolled.length != replacement.length || !replacement.all (fun face => 1 <= face && face <= 6) then
    none
  else some ((destroyManyObjs state [gear]).1, replacement)

private def replacedRollScenario (accept : Bool) : Option Bool := do
  let gear : CardDef :=
    { id := ⟨"simulation-dice-replacement-gear"⟩
      front := { name := "Test reroll equipment", types := [.equipment], subtypes := [.arms]
                 defense := some 0 } }
  let (ready, id) ← placeCard (table [gear]) payer .arms gear
  let branch : Effect := .prim (.gainLife .controller (.varVal ⟨0⟩))
  let roll := Effect.rollDie6 ⟨0⟩ .nil branch
  let continuation := { ready with pending := [.run opponent id false [] [roll, roll]] }
  let (rolling, _) ← (advance 64 continuation []).toOption
  let (staged, faces) ← replaceDice rolling id true accept [6, 3] [1, 2]
  let resolved ← runActions staged (faces.map fun n => ⟨.chance, .die6Roll n⟩)
  let unrelated ← replaceDice rolling id false true [6, 3] [1, 2]
  return faces == (if accept then [1, 2] else [6, 3]) &&
    (staged.zone (.player payer .arms)).isEmpty == accept &&
    unrelated.2 == [6, 3] && (unrelated.1.zone (.player payer .arms)).contains id &&
    (replaceDice rolling id true true [6, 3] [4]).isNone &&
    (replaceDice rolling id true true [6, 3] [4, 7]).isNone &&
    resolved.lifeOf opponent == (if accept then 33 else 39) && resolved.lifeOf payer == 30

#guard replacedRollScenario true == some true
#guard replacedRollScenario false == some true

-- CRU180 allows any distinct subset of options after a hit and applies
-- the chosen effects to all heroes (CR 6.7, 7.5).
private inductive HitChoice where
  | makeAura
  | draw
  | heal
deriving DecidableEq, Repr

private def resolveHitChoices (state : GameState) (source : ObjId) (hit : Bool)
    (token : CardId) (choices : List HitChoice) : Option GameState := do
  if !hit then return state
  else if choices.eraseDups != choices then none else
    let steps := choices.flatMap fun choice => (allPlayers state.playerCount).map fun p =>
      let pref := PlayerRef.seated p
      Effect.prim (match choice with
      | .makeAura => .createToken pref token 1
      | .draw => .draw pref (.const 1)
      | .heal => .gainLife pref (.const 1))
    let staged := { state with pending := [.run payer source false [] steps] }
    ((advance 64 staged []).toOption).map Prod.fst

private def sharedHitScenario (hits : Bool) (choices : List HitChoice) : Option Bool := do
  let attack := attackFixture "Test attack with shared effects" 4 0
  let token : CardDef :=
    { id := ⟨"simulation-shared-aura-token"⟩
      front := { name := "Test aura reward", types := [.token], subtypes := [.aura] } }
  let (withLocal, _) ← placeCard (table [attack, token]) payer .deck attack
  let (withDecks, _) ← placeCard withLocal opponent .deck attack
  let (ready, attackId) ← placeInHand withDecks payer attack
  let defending ← startAttack ready attackId
  let shielded := if hits then defending else
    (execPrim defending opponent attackId [] (.preventDamageOnce .controller (.const 4))).1
  let damaged ← dealCombatDamage shielded
  let link ← damaged.combat.bind CombatChain.activeLink?
  let resolved ← resolveHitChoices damaged attackId link.hit token.id choices
  let took (mode : HitChoice) := hits && choices.contains mode
  let tally (p : PlayerId) (zone : ZoneKind) := (resolved.zone (.player p zone)).length
  let effect (mode : HitChoice) : Nat := if took mode then 1 else 0
  return link.hit == hits && [tally payer .hand, tally opponent .hand] == List.replicate 2 (effect .draw) &&
    [tally payer .permanent, tally opponent .permanent] == List.replicate 2 (effect .makeAura) &&
    resolved.lifeOf payer == 30 + Int.ofNat (effect .heal) &&
    resolved.lifeOf opponent == 30 - (if hits then 4 else 0) + Int.ofNat (effect .heal) &&
    (resolveHitChoices damaged attackId true token.id [.draw, .draw]).isNone

#guard ([[], [.makeAura], [.draw], [.heal], [.makeAura, .draw], [.makeAura, .heal],
  [.draw, .heal], [.makeAura, .draw, .heal]] : List (List HitChoice)).all
    (fun choices => sharedHitScenario true choices == some true)
#guard sharedHitScenario false [.makeAura, .draw, .heal] == some true

-- CRU181 draws for matching names across every graveyard, and the legal
-- card pool is limited to one copy by name (CR 3.8, 8.3.15).
private def linkedBookScenario (previous : Nat) : Option Bool := do
  let book := FabCards.CRU.CRU_181
  let old := { book with id := ⟨"simulation-other-book-printing"⟩ }
  let unrelated := attackFixture "Test unrelated graveyard card" 1 0
  let initial := table [book, old, unrelated]
  let cards ← (List.range previous).foldlM (fun state i =>
    (placeCard state (if i % 2 == 0 then payer else opponent) .graveyard old).map Prod.fst) initial
  let (withOther, _) ← placeCard cards opponent .graveyard unrelated
  let deck ← (List.range 4).foldlM (fun state _ =>
    (placeCard state payer .deck unrelated).map Prod.fst) withOther
  let (ready, id) ← placeInHand deck payer book
  let resolved ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  return (resolved.zone (.player payer .hand)).length == previous + 1 &&
    (resolved.zone (.player payer .deck)).length == 3 - previous &&
    (resolved.poolOf payer).actionPoints == 1 && book.front.pitch.isNone &&
    decide (LegendaryLimitOk ready.cards [book.id, unrelated.id]) &&
    !decide (LegendaryLimitOk ready.cards [old.id, book.id])

#guard linkedBookScenario 0 == some true
#guard linkedBookScenario 1 == some true
#guard linkedBookScenario 2 == some true

-- Snag removes Adrenaline Rush and Pummel bonuses, including bonuses already on the link,
-- while keeping Come to Fight and Pummel's on-hit effect.
private def snagCombatScenario : Option Bool := do
  let snag := CRU_182_B
  let attack := FabCards.MON.MON_263_R
  let setup := FabCards.ARC.ARC_203_R
  let first := FabCards.WTR.WTR_206_R
  let second := FabCards.WTR.WTR_208_B
  let initial := ((table [snag, attack, setup, first, second]).setLife payer 24).setPool payer
    { actionPoints := 1, resources := 10 }
  let (initial, prepare) ← placeInHand initial payer setup
  let (initial, attackId) ← placeInHand initial payer attack
  let (initial, firstId) ← placeInHand initial payer first
  let (initial, secondId) ← placeInHand initial payer second
  let (initial, snagId) ← placeInHand initial opponent snag
  let play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩
  let pummel (state : GameState) (id : ObjId) :=
    runActions state (play id :: ⟨.player payer, .pickMode 1⟩ :: passBoth)
  let power (state : GameState) := (state.combat.bind CombatChain.activeLink?).map (linkAttackPower state)
  let fueled ← runActions initial (play prepare :: passBoth)
  let announced ← runActions fueled [play attackId]
  let [trigger] ← some announced.pendingTriggers | none
  let defending ← runActions announced ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth ++ passBoth ++ passBoth)
  let reaction ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let boosted ← pummel reaction firstId
  let waiting ← runActions boosted [⟨.player payer, .pass⟩, ⟨.player opponent, .playCard snagId⟩]
  let restricted ← runActions waiting [⟨.player opponent, .pass⟩, ⟨.player payer, .pass⟩]
  let later ← pummel restricted secondId
  let hit ← runActions later passBoth
  return snag.status == .full && power reaction == some 10 && power boosted == some 14 &&
    power waiting == some 14 && power restricted == some 7 && power later == some 7 &&
    hit.lifeOf opponent == 23 && hit.pendingTriggers.length == 2

-- Base changes, reductions and power counters survive the restriction, including outside combat.
private def snagStagesScenario : Option Bool := do
  let attack := attackFixture "Test staged Snag attack" 4 0
  let (initial, card) ← placeInHand (table [attack, CRU_182_B]) payer attack
  let (initial, snag) ← placeInHand initial payer CRU_182_B
  let initial := updateSingleObject initial card (·.addCounterVal .plusOnePower 1)
  let mod (id : Nat) (source : ObjId) (op : EffectOp) (reaction : Bool := false) : ContinuousEffect :=
    { id, source, controller := payer, target := .obj card, op, timestamp := ⟨id⟩
      attackReactionSource := reaction, duration := .permanent }
  let effects := [mod 10 card (.setBasePower 6), mod 11 card (.mulPower 2), mod 12 card (.addPower 3),
    mod 13 ⟨999⟩ (.addPower 4) true, mod 14 ⟨998⟩ (.addPower 2), mod 15 ⟨999⟩ (.addPower (-1)) true]
  let ready := { initial with activeEffects := effects, nextTimestamp := 20 }
  let restricted ← runActions ready (⟨.player payer, .playCard snag⟩ :: passBoth)
  let (expired, _) ← microStep { restricted with pending := [.endTurnFinish] }
  let power (state : GameState) := (state.characteristics card).bind (·.power)
  return power ready == some 21 && power restricted == some 8 && power expired == some 21

-- An Attack Reaction can still modify a weapon attack on the same turn.
private def snagWeaponScenario : Option Bool := do
  let weapon := FabCards.WTR.WTR_078
  let razor := FabCards.WTR.WTR_209_R
  let (initial, weaponId) ← placeCard (table [weapon, razor, CRU_182_B]) payer .weapon weapon
  let (initial, razorId) ← placeInHand initial payer razor
  let (initial, snagId) ← placeInHand initial payer CRU_182_B
  let restricted ← runActions initial (⟨.player payer, .playCard snagId⟩ :: passBoth)
  let defending ← runActions restricted (⟨.player payer, .attackWeapon weaponId⟩ :: (passBoth ++ passBoth))
  let reaction ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let resolved ← runActions reaction ([⟨.player payer, .playCard razorId⟩,
    ⟨.player payer, .pickMode 0⟩] ++ passBoth)
  let link ← resolved.combat.bind CombatChain.activeLink?
  return link.attackSource == some weaponId && linkAttackPower resolved link == 4

-- Head Shot's own bonus follows it from arsenal to the stack and then to the combat chain.
private def snagArsenalScenario : Option Bool := do
  let arrow := FabCards.ARC.ARC_057_R
  let (initial, bowId) ← placeCard (table [CRU_121, CRU_182_B, arrow]) payer .weapon CRU_121
  let (initial, arrowId) ← placeInHand initial payer arrow
  let (initial, snagId) ← placeInHand initial payer CRU_182_B
  let loaded ← runActions initial (⟨.player payer, .activateAbility bowId 0 none⟩ :: passBoth ++
    [⟨.player payer, .pickShuffleCard (some arrowId)⟩, ⟨.player payer, .pickShuffleCard none⟩])
  let [trigger] ← some loaded.pendingTriggers | none
  let arrowInArsenal ← (loaded.zone (.player payer .arsenal)).head?
  let buffed ← runActions loaded ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let ordinary ← startAttack buffed arrowInArsenal
  let restricted ← runActions buffed (⟨.player payer, .playCard snagId⟩ :: passBoth)
  let muted ← startAttack restricted arrowInArsenal
  let ordinaryLink ← ordinary.combat.bind CombatChain.activeLink?
  let mutedLink ← muted.combat.bind CombatChain.activeLink?
  return linkAttackPower ordinary ordinaryLink == 6 && linkAttackPower muted mutedLink == 4

-- An equipment ability used at Attack Reaction timing still grants power.
private def snagEquipmentScenario : Option Bool := do
  let attack := FabCards.WTR.WTR_086_R
  let equipment := FabCards.WTR.WTR_080
  let (initial, equipmentId) ← placeCard (table [CRU_182_B, attack, equipment]) payer .arms equipment
  let (initial, attackId) ← placeInHand initial payer attack
  let (initial, snagId) ← placeInHand initial payer CRU_182_B
  let restricted ← runActions initial (⟨.player payer, .playCard snagId⟩ :: passBoth)
  let defending ← startAttack restricted attackId
  let reaction ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let link ← reaction.combat.bind CombatChain.activeLink?
  let target ← link.attack
  let boosted ← runActions reaction (⟨.player payer, .activateAbility equipmentId 0 (some target)⟩ :: passBoth)
  let boostedLink ← boosted.combat.bind CombatChain.activeLink?
  return linkAttackPower boosted boostedLink == linkAttackPower reaction link + 1

#guard snagCombatScenario == some true
#guard snagStagesScenario == some true
#guard snagWeaponScenario == some true
#guard snagArsenalScenario == some true
#guard snagEquipmentScenario == some true

-- CRU183–CRU185 load each eligible hero's top card face down on hit.
-- Playing the attack from arsenal grants Go Again even on a miss (CR 3.3, 7.5, 8.3.5).
private def sharedArsenalScenario (attack : CardDef) (fromArsenal hits occupied : Bool)
    (emptyDeck : Bool := false) : Option Bool := do
  let power ← attack.front.power
  let card (name : String) : CardDef :=
    { id := ⟨name⟩, front := { name, types := [.action] } }
  let mine := card "Test attacker's top card"
  let other := card "Test defender's top card"
  let incumbent := card "Test occupied arsenal"
  let start := table [attack, mine, other, incumbent]
  let (withMine, topMine) ← placeCard start payer .deck mine
  let (withOther, topOther) ← placeCard withMine opponent .deck other
  let ready ← if occupied then (placeCard withOther opponent .arsenal incumbent).map Prod.fst
    else some withOther
  let (withAttack, id) ← placeCard ready payer (if fromArsenal then .arsenal else .hand) attack
  let defending ← startAttack withAttack id
  let shielded := if hits then defending else
    (execPrim defending opponent id [] (.preventDamageOnce .controller (.const power))).1
  let damaged ← dealCombatDamage shielded
  let link ← damaged.combat.bind CombatChain.activeLink?
  let prepared ← if emptyDeck then
    (moveObj damaged topMine (.player payer .graveyard)).map Prod.fst else some damaged
  let resolved ← if hits then do
    let [trigger] := prepared.pendingTriggers | none
    runActions prepared ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
    else some prepared
  let done ← runActions resolved passBoth
  let knows (player : PlayerId) (card : CardDef) :=
    (done.zone (.player player .arsenal)).any fun id =>
      (done.obj? id).any (·.faceDown) && (done.cardDefOf? id).any (·.id == card.id)
  return damaged.pendingTriggers.length == (if hits then 1 else 0) &&
    link.hit == hits && link.playedFromArsenal == fromArsenal &&
    linkHasKeyword done link .goAgain == fromArsenal &&
    (done.poolOf payer).actionPoints == (if fromArsenal then 1 else 0) &&
    knows payer mine == (hits && !emptyDeck) && knows opponent other == (hits && !occupied) &&
    (done.zone (.player payer .deck)).contains topMine == (!hits && !emptyDeck) &&
    (done.zone (.player opponent .deck)).contains topOther == (!hits || occupied) &&
    (done.zone (.player opponent .arsenal)).length == (if hits || occupied then 1 else 0)

#guard sharedArsenalScenario FabCards.CRU.CRU_183_R true true false == some true
#guard sharedArsenalScenario FabCards.CRU.CRU_184_Y false true true == some true
#guard sharedArsenalScenario FabCards.CRU.CRU_185_B true true true == some true
#guard sharedArsenalScenario FabCards.CRU.CRU_183_R true false false == some true
#guard sharedArsenalScenario FabCards.CRU.CRU_185_B false true false true == some true

private def commotionScenario (mode : Nat) (multiplayer : Bool := false) :
    Option Bool := do
  let attack := CRU_180_R
  let quicken := FabCards.WTR.WTR_225
  let draw := attackFixture "Test draw for Coax a Commotion" 3 0
  let (third, fourth) : PlayerId × PlayerId := (⟨2⟩, ⟨3⟩)
  let duel := table [attack, quicken, draw]
  let initial := if multiplayer then
    { (duel.setLife third 30).setLife fourth 30 with
      config := { format := .upf, mode := .upf 4, ruleSet := .coreOnly }
      turnOrder := [third, payer, opponent, fourth] }
    else duel
  let order := if multiplayer then [payer, opponent, fourth, third] else [payer, opponent]
  let passes := order.map fun player => (⟨.player player, .pass⟩ : Action)
  let ready ← order.foldlM (fun state player =>
    (placeCard state player .deck draw).map Prod.fst) initial
  let (holding, id) ← placeInHand ready payer attack
  let declare : List Action := if multiplayer then [⟨.player payer, .pickHeroTarget opponent⟩] else []
  let defending ← runActions holding (⟨.player payer, .playCard id⟩ :: (declare ++ passes ++ passes))
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passes ++ passes))
  let [trigger] := hit.pendingTriggers | none
  let choosing ← runActions hit
    [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  let options := List.range 8 |>.map fun idx => (⟨.player payer, .pickMode idx⟩ : Action)
  let stacked ← runActions choosing [⟨.player payer, .pickMode mode⟩]
  let [layer] := stacked.zone .stack | none
  let (resolved, events) ← passes.foldlM (fun (state, trace) action => do
    let (state, emitted) ← (step 64 state action).toOption
    some (state, trace ++ emitted)) (stacked, [])
  let expected := (if mode.testBit 0 then [0] else []) ++
    (if mode.testBit 1 then [1] else []) ++ (if mode.testBit 2 then [2] else [])
  let actual := events.filterMap fun
    | .tokenCreated creator recipient token => some (0, creator, recipient, token == quicken.id)
    | .drawn player _ => some (1, player, player, true)
    | .lifeGained player 1 => some (2, player, player, true)
    | _ => none
  return choosing.zone .stack == [] && legalFrameActions choosing == options &&
    (runActions choosing [⟨.player opponent, .pickMode mode⟩]).isNone &&
    (runActions choosing [⟨.player payer, .pickMode 8⟩]).isNone &&
    (stacked.layerMeta.get? layer.n).any (fun info => info.triggerEffect == trigger.modes[mode]?) &&
    stacked.pendingTriggers.isEmpty &&
    actual == (expected.flatMap fun index => order.map fun player => (index, player, player, true)) &&
    order.all (fun player =>
      (stacked.zone (.player player .hand)).isEmpty &&
      (stacked.zone (.player player .permanent)).isEmpty &&
      (resolved.zone (.player player .hand)).length == (if mode.testBit 1 then 1 else 0) &&
      (resolved.zone (.player player .permanent)).length == (if mode.testBit 0 then 1 else 0) &&
      resolved.lifeOf player == (if player == opponent then 26 else 30) +
        (if mode.testBit 2 then 1 else 0))

#guard (List.range 8).all (fun mode => commotionScenario mode == some true)
#guard commotionScenario 7 true == some true

private def treasure (name : String) (abilities : List Ability := []) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.token], subtypes := [.item], abilities } }

private def copper : CardDef :=
  treasure "Test copper treasure" [.activated .action false { actionPoints := 1, resources := 4 }
    [{ cost := .destroySelf }] none true { body := .prim (.draw .controller (.const 1)) }]

-- CRU188 uses one complete treasure option or the ordinary asset payment.
private def treasureDrawScenario (option : Option Nat) (tax : Nat := 0) : Option Bool := do
  let cash := CRU_188_Y
  let copper := CRU_197
  let silver := treasure "Silver"
  let gold := treasure "Gold"
  let filler := attackFixture "Test drawn card" 1 0
  let start := table [cash, copper, silver, gold, filler]
  let owned := createTokens (createTokens (createTokens start payer copper.id 5) payer silver.id 3)
    payer gold.id 2
  let (deck, _) ← placeCard (createTokens owned opponent gold.id 1) payer .deck filler
  let (holding, _) ← placeCard deck payer .deck filler
  let (ready, id) ← placeInHand holding payer cash
  let arena := Zone.player payer .permanent
  let otherArena := Zone.player opponent .permanent
  let other ← (ready.zone otherArena).head?
  let eligible (card : CardDef) := (ready.zone arena).filter fun treasure =>
    (ready.cardDefOf? treasure).any (·.id == card.id)
  let adjustment : ContinuousEffect :=
    { id := ready.nextTimestamp, source := id, controller := opponent
      target := .cardPlaysBy payer .any false, op := .addCostRes tax
      timestamp := ⟨ready.nextTimestamp⟩, duration := .thisTurn }
  let funded := { ready.setPool payer { actionPoints := 1, resources := tax + if option.isNone then 4 else 0 } with
    activeEffects := [adjustment], nextTimestamp := ready.nextTimestamp + 1 }
  let play : Action := ⟨.player payer, .playCard id⟩
  let decline : Action := ⟨.player payer, .pickMay false⟩
  let accept : Action := ⟨.player payer, .pickMay true⟩
  let pick (target : ObjId) : Action := ⟨.player payer, .pickObjectTarget target⟩
  let choose ← runActions funded [play]
  let scarce := (((eligible copper).take 2) ++ (eligible silver).take 2).foldl removeNonPhysObj funded
  let goldOnly ← runActions scarce [play]
  let onlyGoldOffered := match goldOnly.pending with
    | .chooseOptionalPlayCost _ _ _ _ _ (.permanentsInsteadOfResources _ filter 1 []) :: _ =>
      filter.nameIn == ["Gold"]
    | _ => false
  let (paid, spent) ← match option with
    | none => do
      let paid ← runActions choose (List.replicate 3 decline)
      pure (paid, [])
    | some index => do
      let (card, count) ← ([(copper, 4), (silver, 2), (gold, 1)] : List (CardDef × Nat))[index]?
      let spend := ((eligible card).reverse).take count
      let wrongKind ← (eligible (if index == 0 then silver else copper)).head?
      let picking ← runActions choose (List.replicate index decline ++ [accept])
      let canceled ← runActions picking [⟨.player payer, .cancelPlay⟩]
      if (picking.zone arena) != (ready.zone arena) || (canceled.zone arena) != (ready.zone arena) ||
          canceled.zone (.player payer .hand) != [id] ||
          canceled.poolOf payer != funded.poolOf payer ||
          (runActions picking [pick wrongKind]).isSome || (runActions picking [pick other]).isSome
        then none else do
          if count > 1 then
            let first ← spend.head?
            let next ← runActions picking [pick first]
            if (runActions next [pick first]).isSome then none else some ()
          else some ()
          let paid ← runActions picking (spend.map pick)
          pure (paid, spend)
  let layer ← (paid.zone .stack).head?
  let resolved ← runActions paid passBoth
  let withoutPoint := funded.setPool payer { resources := 10 }
  return onlyGoldOffered && !(canPlayCard withoutPoint payer id) &&
    (paid.zone arena) == (ready.zone arena).filter (!spent.contains ·) && paid.zone otherArena == [other] &&
    (paid.zone (.player payer .hand)).isEmpty && (paid.poolOf payer).actionPoints == 0 &&
    (paid.poolOf payer).resources == 0 && !((paid.layerMeta.get? layer.n).any (·.additionalCostPaid)) &&
    (resolved.zone (.player payer .hand)).length == 2 && (resolved.poolOf payer).actionPoints == 1

#guard treasureDrawScenario none == some true
#guard treasureDrawScenario (some 0) == some true
#guard treasureDrawScenario (some 1) == some true
#guard treasureDrawScenario (some 2) 2 == some true

-- A replacement of the declared destruction cost does not undo a paid play (CR 5.1.9a).
private def replacedTreasureCostScenario : Option Bool := do
  let cash := CRU_188_Y
  let gold : CardDef :=
    { id := ⟨"simulation-replaced-gold"⟩
      front := { name := "Gold", types := [.action], subtypes := [.item], abilities := [
        .replacement .standard (.selfWouldGoToGraveyard .any)
          { body := .prim (.moveCard .self_ .deck .bottom true) }] } }
  let initial := (table [cash, gold]).setPool payer { actionPoints := 1 }
  let (funded, goldId) ← placeCard initial payer .permanent gold
  let (ready, cashId) ← placeInHand funded payer cash
  let choosing ← runActions ready [⟨.player payer, .playCard cashId⟩, ⟨.player payer, .pickMay true⟩]
  let (paid, events) ← (step 64 choosing ⟨.player payer, .pickObjectTarget goldId⟩).toOption
  let returned ← (paid.zone (.player payer .deck)).head?
  let layer ← (paid.zone .stack).head?
  return !(events.contains (.destroyed goldId)) && (paid.zone (.player payer .permanent)).isEmpty &&
    (paid.cardDefOf? returned).any (·.id == gold.id) && (paid.obj? returned).any (·.faceDown) &&
    (paid.cardDefOf? layer).any (·.id == cash.id) && (paid.poolOf payer).actionPoints == 0

#guard replacedTreasureCostScenario == some true

-- CRU189–CRU191 enhance one selected defending attack action card
-- with the strip-specific amount of defense (CR 6.2, 7.3, 7.4).
private def raiseChosenDefense (state : GameState) (source target : ObjId) (bonus : Int) :
    Option GameState := do
  let link ← state.combat.bind CombatChain.activeLink?
  let chars ← state.characteristics target
  if !link.defending.contains target || state.locate target != some .combatChain ||
      !chars.types.contains .action || !chars.subtypes.contains .attack then none
  else
    let id := state.nextTimestamp
    let effect : ContinuousEffect :=
      { id, source, controller := opponent, target := .obj target, op := .addDefense bonus
        timestamp := ⟨id⟩, duration := .thisChainLink }
    return { state with activeEffects := state.activeEffects ++ [effect], nextTimestamp := id + 1 }

private def targetedDefenseScenario (bonus : Int) : Option Bool := do
  let attack := attackFixture "Test heavy attack" 10 0
  let blocker := attackFixture "Test attack action that defends" 2 0
  let armor : CardDef :=
    { id := ⟨"simulation-defense-bonus-armor"⟩
      front := { name := "Test equipment", types := [.equipment], subtypes := [.head], defense := some 2 } }
  let instant : CardDef :=
    { id := ⟨"simulation-targeted-defense-instant"⟩
      front := { name := "Test defense boost", types := [.instant] } }
  let start := table [attack, blocker, armor, instant]
  let (withAttack, id) ← placeInHand start payer attack
  let (withBlocker, defender) ← placeInHand withAttack opponent blocker
  let (withSecond, notDefending) ← placeInHand withBlocker opponent blocker
  let (withArmor, armorId) ← placeCard withSecond opponent .head armor
  let (ready, instantId) ← placeInHand withArmor opponent instant
  let defending ← startAttack ready id
  let reacting ← runActions defending
    ([⟨.player opponent, .defendCard defender⟩, ⟨.player opponent, .defendCard armorId⟩,
      ⟨.player opponent, .defendDone⟩] ++ passBoth)
  let played ← runActions reacting [⟨.player payer, .pass⟩, ⟨.player opponent, .playCard instantId⟩]
  let source ← (played.zone .stack).head?
  let resolved ← runActions played passBoth.reverse
  let current ← resolved.combat.bind CombatChain.activeLink?
  let defendingCard ← current.defendingFromHand.head?
  let raised ← raiseChosenDefense resolved source defendingCard bonus
  let damaged ← runActions raised passBoth
  let final ← damaged.combat.bind CombatChain.activeLink?
  let (lost, _) ← moveObj resolved defendingCard (.player opponent .graveyard)
  return (raiseChosenDefense resolved source notDefending bonus).isNone &&
    (raiseChosenDefense resolved source armorId bonus).isNone &&
    (raiseChosenDefense lost source defendingCard bonus).isNone &&
    objEffectiveDefense raised defendingCard == some (3 + bonus) &&
    objEffectiveDefense raised armorId == some 2 &&
    linkAttackPower raised current == 10 && final.damageDealt == (5 - bonus).toNat &&
    objEffectiveDefense (raised.expireEffects .thisChainLink) defendingCard == some 3

#guard targetedDefenseScenario 4 == some true
#guard targetedDefenseScenario 3 == some true
#guard targetedDefenseScenario 2 == some true

-- CRU192–CRU193 exercise printed cost, power and defense with no
-- additional attack effect (CR 5.1, 7.3, 7.5).
private def basicAttackScenario (id : CardId) (power : Int) : Option Bool := do
  let attack ← FabCards.throughCruDB.find? id
  let (withAttacker, attacker) ← placeInHand (table [attack]) payer attack
  let (ready, blocker) ← placeInHand withAttacker opponent attack
  let defending ← startAttack ready attacker
  let blocked ← runActions defending [⟨.player opponent, .defendCard blocker⟩]
  let damaged ← dealCombatDamage blocked
  let link ← damaged.combat.bind CombatChain.activeLink?
  let finished ← runActions damaged passBoth
  return (damaged.poolOf payer).resources == 4 && linkTotalDefense damaged link == 3 &&
    linkAttackPower damaged link == power.toNat && link.damageDealt == (power - 3).toNat &&
    damaged.pendingTriggers.isEmpty && (finished.poolOf payer).actionPoints == 0

#guard basicAttackScenario ⟨"CRU_192_R"⟩ 6 == some true
#guard basicAttackScenario ⟨"CRU_193_Y"⟩ 5 == some true

-- CRU197 pays resources and sacrifices the selected token before the draw.
-- Separate tokens can be spent sequentially in the same turn (CR 5.2, 8.3.5, 8.5.2).
private def spendCopperScenario : Option Bool := do
  let top := attackFixture "Test copper draw" 1 0
  let funded := (table [top, copper]).setPool payer { actionPoints := 1, resources := 8 }
  let tokens := createTokens funded payer copper.id 2
  let (withDeck, _) ← placeCard tokens payer .deck top
  let (ready, _) ← placeCard withDeck payer .deck top
  let zone := Zone.player payer .permanent
  let [first, second] ← some (ready.zone zone) | none
  let use (id : ObjId) : Action := ⟨.player payer, .activateAbility id 0 none⟩
  let paid ← runActions ready [use first]
  let drew ← runActions paid passBoth
  let next ← runActions drew [use second]
  let finished ← runActions next passBoth
  let short := ready.setPool payer { actionPoints := 1, resources := 3 }
  return !(legalActions short).contains (use first) &&
    paid.zone zone == [second] && (paid.poolOf payer).resources == 4 &&
    (paid.poolOf payer).actionPoints == 0 && (paid.zone (.player payer .hand)).isEmpty &&
    (drew.zone (.player payer .hand)).length == 1 && (drew.poolOf payer).actionPoints == 1 &&
    !(legalActions drew).contains (use first) && (legalActions drew).contains (use second) &&
    (finished.zone zone).isEmpty && (finished.zone (.player payer .hand)).length == 2 &&
    (finished.poolOf payer).resources == 0 && (finished.poolOf payer).actionPoints == 1

#guard spendCopperScenario == some true

end FabTest.CruGenericSimulations
