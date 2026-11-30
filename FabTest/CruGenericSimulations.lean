module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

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

end FabTest.CruGenericSimulations
