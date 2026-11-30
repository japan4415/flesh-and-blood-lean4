module

import FabTest.CruSimulationFixtures
import FabCards.ThroughCru
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughCru

/-! # Crucible of War Generic rule simulations -/

namespace FabTest.CruGenericSimulations

open Fab FabTest.CruSimulationFixtures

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
  let sword : CardDef :=
    { id := ⟨"simulation-rusting-sword"⟩
      front := { name := "Test rusting sword", types := [.weapon], subtypes := [.sword, .twoHanded]
                 power := some 4, abilities := [
                   .activated .action true { actionPoints := 1, resources := 2 } [] none false
                     { body := .prim .weaponAttack },
                   .triggered .onStartOfEndPhase false none (some (.not_ (.sourceCounterLt rust 3)))
                     { body := .prim (.destroy .self_) }] } }
  let (equipped, id) ← placeCard (table [sword]) payer .weapon sword
  let ready := updateSingleObject equipped id (·.addCounterVal rust initial)
  let swing : Action := ⟨.player payer, .attackWeapon id⟩
  let paid ← runActions ready [swing]
  let rusted := updateSingleObject paid id (·.addCounterVal rust 1)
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
  return (rusted.obj? id).any (fun obj => obj.counterCount rust == initial + 1) &&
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
  let name := "Test named legendary book"
  let old : CardDef :=
    { id := ⟨"simulation-other-book-printing"⟩
      front := { name, types := [.action], supertypes := [.generic], keywords := [.legendary, .goAgain] } }
  let unrelated := attackFixture "Test unrelated graveyard card" 1 0
  let initial := table [old, unrelated]
  let cards ← (List.range previous).foldlM (fun state i =>
    (placeCard state (if i % 2 == 0 then payer else opponent) .graveyard old).map Prod.fst) initial
  let (withOther, _) ← placeCard cards opponent .graveyard unrelated
  let deck ← (List.range 4).foldlM (fun state _ =>
    (placeCard state payer .deck unrelated).map Prod.fst) withOther
  let named := (allPlayers deck.playerCount).flatMap (fun p => deck.zone (.player p .graveyard))
  let counted := named.countP (fun id => (deck.objectFace? id).any (·.name == name))
  let book : CardDef :=
    { id := ⟨"simulation-resolving-book"⟩
      front := { name, types := [.action], supertypes := [.generic]
                 keywords := [.legendary, .goAgain], cost := some { actionPoints := 1 }
                 playEffect := some { body := .prim (.draw .controller (.const (counted + 1))) } } }
  let prepared := { deck with cards := ⟨book :: deck.cards.cards⟩ }
  let (ready, id) ← placeInHand prepared payer book
  let resolved ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  return counted == previous && (resolved.zone (.player payer .hand)).length == previous + 1 &&
    (resolved.zone (.player payer .deck)).length == 3 - previous &&
    (resolved.poolOf payer).actionPoints == 1 && book.front.pitch.isNone &&
    decide (LegendaryLimitOk ready.cards [book.id, unrelated.id]) &&
    !decide (LegendaryLimitOk ready.cards [old.id, book.id])

#guard linkedBookScenario 0 == some true
#guard linkedBookScenario 1 == some true
#guard linkedBookScenario 2 == some true

-- CRU182 removes positive additive power from own and attack-reaction sources,
-- including earlier additions, while preserving other sources and the base
-- (CR 6.3.2, 6.3.3).
private def additivePowerWithRestriction (state : GameState) (id : ObjId)
    (attackReactionSources : List ObjId) (turn : Nat) : Option Int :=
  let attackAction := (state.characteristics id).any fun chars =>
    chars.types.contains .action && chars.subtypes.contains .attack
  let filtered := if state.turn != turn || !attackAction then state.activeEffects else
    state.activeEffects.filter fun effect =>
      !(effect.target == .obj id && (effect.source == id ||
        attackReactionSources.contains effect.source) && (match effect.op with
        | .addPower delta => delta > 0
        | _ => false))
  ({ state with activeEffects := filtered }.characteristics id).bind (·.power)

private def restrictPowerScenario : Option Bool := do
  let attacker := attackFixture "Test attack with power changes" 4 0
  let instant : CardDef :=
    { id := ⟨"simulation-power-restriction-instant"⟩
      front := { name := "Test power restriction", types := [.instant] } }
  let weapon : CardDef :=
    { id := ⟨"simulation-restriction-exempt-weapon"⟩
      front := { name := "Test weapon", types := [.weapon], power := some 3 } }
  let reaction : CardDef :=
    { id := ⟨"simulation-attack-reaction-source"⟩
      front := { name := "Test attack reaction", types := [.attackReaction] } }
  let (holding, id) ← placeInHand (table [attacker, instant, reaction, weapon]) payer attacker
  let (withWeapon, weaponId) ← placeCard holding payer .weapon weapon
  let (withReaction, fromReaction) ← placeCard withWeapon payer .graveyard reaction
  let (ready, instantId) ← placeInHand withReaction payer instant
  let defending ← startAttack ready id
  let link ← defending.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let mod (id : Nat) (target origin : ObjId) (op : EffectOp) : ContinuousEffect :=
    { id, source := origin, controller := payer, target := .obj target, op, timestamp := ⟨id⟩ }
  let affects := [mod 1 source source (.addPower 3),
    mod 2 source fromReaction (.addPower 4), mod 3 source ⟨999⟩ (.addPower 2),
    mod 4 source fromReaction (.subPower 1), mod 5 source source (.setBasePower 6),
    mod 6 weaponId fromReaction (.addPower 1)]
  let powered := { defending with activeEffects := affects }
  let window ← runActions powered (⟨.player opponent, .defendDone⟩ :: passBoth)
  let resolved ← runActions window (⟨.player payer, .playCard instantId⟩ :: passBoth)
  let later := { resolved with
    activeEffects := resolved.activeEffects ++ [mod 7 source fromReaction (.addPower 5)] }
  let before := (powered.characteristics source).bind (·.power)
  let active (board : GameState) (id : ObjId) :=
    additivePowerWithRestriction board id [fromReaction] resolved.turn
  return before == some 14 && active resolved source == some 7 && active later source == some 7 &&
    active resolved weaponId == some 4 &&
    active { later with turn := later.turn + 1 } source == some 19

#guard restrictPowerScenario == some true

-- CRU183–CRU185 load each eligible hero's top card face down on hit.
-- Playing the attack from arsenal grants Go Again even on a miss (CR 3.3, 7.5, 8.3.5).
private def loadTopIntoEmptyArsenals (state : GameState) (hit : Bool) : GameState :=
  if !hit then state else
    (allPlayers state.playerCount).foldl (fun board player =>
      let arsenal := Zone.player player .arsenal
      if !(board.zone arsenal).isEmpty then board else
        match (board.zone (.player player .deck)).head? with
        | none => board
        | some top => ((moveObj board top arsenal .top true).map Prod.fst).getD board) state

private def sharedArsenalScenario (power : Int) (fromArsenal hits occupied : Bool) : Option Bool := do
  let base := attackFixture "Test arsenal-loading attack" power 0
  let body := Effect.ifThen .playedFromArsenal
    (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) .nop
  let attack := { base with front := { base.front with playEffect := some { body } } }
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
  let resolved := loadTopIntoEmptyArsenals damaged link.hit
  let done ← runActions resolved passBoth
  let knows (player : PlayerId) (card : CardDef) :=
    (done.zone (.player player .arsenal)).any fun id =>
      (done.obj? id).any (·.faceDown) && (done.cardDefOf? id).any (·.id == card.id)
  let (withoutDeck, _) ← moveObj damaged topMine (.player payer .graveyard)
  let empty := loadTopIntoEmptyArsenals withoutDeck true
  return link.hit == hits && link.playedFromArsenal == fromArsenal &&
    linkHasKeyword done link .goAgain == fromArsenal &&
    (done.poolOf payer).actionPoints == (if fromArsenal then 1 else 0) &&
    knows payer mine == hits && knows opponent other == (hits && !occupied) &&
    (done.zone (.player payer .deck)).contains topMine == !hits &&
    (done.zone (.player opponent .deck)).contains topOther == (!hits || occupied) &&
    (done.zone (.player opponent .arsenal)).length == (if hits || occupied then 1 else 0) &&
    (empty.zone (.player payer .arsenal)).isEmpty

#guard sharedArsenalScenario 3 true true false == some true
#guard sharedArsenalScenario 2 false true true == some true
#guard sharedArsenalScenario 1 true true true == some true
#guard sharedArsenalScenario 3 true false false == some true

private def treasure (name : String) (abilities : List Ability := []) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.token], subtypes := [.item], abilities } }

private def copper : CardDef :=
  treasure "Test copper treasure" [.activated .action false { actionPoints := 1, resources := 4 }
    [{ cost := .destroySelf }] none true { body := .prim (.draw .controller (.const 1)) }]

private def silver : CardDef := treasure "Test silver treasure"
private def gold : CardDef := treasure "Test gold treasure"

-- CRU188 replaces the entire resource payment with one exact treasure
-- alternative while retaining the action point cost (CR 5.1.3, 5.1.7).
private def treasurePayment (state : GameState) (selection : List ObjId) : Option GameState := do
  let legal (token : CardDef) (quantity : Nat) :=
    selection.length == quantity && selection.all fun id =>
      (state.locate id).any (·.isArena) &&
      (state.obj? id).any (fun obj => obj.kind == .token token.id && !obj.faceDown) &&
      (state.characteristics id).any (·.controller == payer)
  if selection.eraseDups != selection ||
      !(legal copper 4 || legal silver 2 || legal gold 1) then none
  else some (destroyManyObjs state selection).1

private def treasureDrawScenario (paidWith : Option CardDef) (needed : Nat) : Option Bool := do
  let nominal : CardDef :=
    { id := ⟨"simulation-alternative-treasure-action"⟩
      front := { name := "Test treasure action", types := [.action], keywords := [.goAgain]
                 cost := some { actionPoints := 1, resources := 4 }
                 playEffect := some { body := .prim (.draw .controller (.const 2)) } } }
  let filler := attackFixture "Test drawn card" 1 0
  let start := table [nominal, copper, silver, gold, filler]
  let own := createTokens (createTokens (createTokens start payer copper.id 4) payer silver.id 2)
    payer gold.id 1
  let both := createTokens own opponent gold.id 1
  let (withDeck, _) ← placeCard both payer .deck filler
  let (holding, _) ← placeCard withDeck payer .deck filler
  let (ready, id) ← placeInHand holding payer nominal
  let arena := Zone.player payer .permanent
  let belongs (state : GameState) (id : ObjId) (card : CardDef) :=
    (state.cardDefOf? id).any (·.id == card.id)
  let ownByKind (kind : CardDef) := (ready.zone arena).filter fun id => belongs ready id kind
  let other ← (ready.zone (.player opponent .permanent)).head?
  let ownCopper ← (ownByKind copper).head?
  let ownSilver ← (ownByKind silver).head?
  let funded : GameState ← match paidWith with
    | none => some (ready.setPool payer { actionPoints := 1, resources := 4 })
    | some tokens => do
      let prepaid ← treasurePayment ready (ownByKind tokens)
      let paid := { nominal with front := { nominal.front with cost := some { actionPoints := 1 } } }
      let register := { prepaid with cards := ⟨paid :: prepaid.cards.cards.filter (·.id != nominal.id)⟩ }
      some (register.setPool payer { actionPoints := 1 })
  let consuming ← runActions funded [⟨.player payer, .playCard id⟩]
  let resolved ← runActions consuming passBoth
  return (treasurePayment ready [other]).isNone &&
    (treasurePayment ready [ownCopper, ownSilver]).isNone &&
    (treasurePayment ready [ownSilver, ownSilver]).isNone &&
    (treasurePayment ready ((ownByKind copper).take 3)).isNone &&
    (consuming.zone arena).length == 7 - needed &&
    consuming.zone (.player opponent .permanent) == [other] &&
    (consuming.zone (.player payer .hand)).isEmpty &&
    (consuming.poolOf payer).actionPoints == 0 && (consuming.poolOf payer).resources == 0 &&
    (resolved.zone (.player payer .hand)).length == 2 && (resolved.poolOf payer).actionPoints == 1

#guard treasureDrawScenario none 0 == some true
#guard treasureDrawScenario (some copper) 4 == some true
#guard treasureDrawScenario (some silver) 2 == some true
#guard treasureDrawScenario (some gold) 1 == some true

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
