module

import FabTest.CruSimulationFixtures
import FabCards.MON
meta import FabTest.CruSimulationFixtures
meta import FabCards.MON

/-! # Monarch Shadow Runeblade play and banishment history -/

namespace FabTest.MonRunebladeOriginSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) (life : Int := 20) : GameState :=
  let base : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 2, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((base.setLife payer life).setLife opponent 20).setPool payer { resources := 5, actionPoints := 3 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def damage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def runEffect (state : GameState) (source : ObjId) (effects : List Effect) :
    Option (GameState × List Event) :=
  (advance 64 { state with pending := .run payer source false [] effects :: state.pending } []).toOption

private def allowBanished (state : GameState) (id : ObjId) : GameState :=
  let permission : ContinuousEffect :=
    { id := state.nextTimestamp, source := id, controller := payer, target := .obj id
      op := .allowBanishedPlay none, duration := .thisTurn, timestamp := ⟨state.nextTimestamp⟩ }
  { state with activeEffects := permission :: state.activeEffects, nextTimestamp := state.nextTimestamp + 1 }

private def historyFromBanishment (events : List Event) (id : ObjId) : Bool :=
  events.any fun
    | .moved old _ (.player owner .banished) .stack => owner == payer && old == id
    | _ => false

private def actionCard (name : String) (attack : Bool) (tags : List Supertype := [])
    (keywords : List KeywordInst := []) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := if attack then [.attack] else []
               supertypes := tags, keywords, cost := some { actionPoints := 1 }
               power := if attack then some 2 else none, defense := some 3 } }

-- MON153–MON154 create the token before the hero's action resolves. Supply
-- the creation as an additional cost and arm the bonus on the first eligible play.
private def heroScenario (life : Int) (tags : List Supertype) (attack : Bool) : Option Bool := do
  let shadow := Supertype.talent .shadow
  let runeblade := Supertype.class_ .runeblade
  let token : CardDef :=
    { id := ⟨"simulation-activation-shackle"⟩
      front := { name := "Test activation aura", types := [.token], subtypes := [.aura]
                 abilities := [.triggered .onStartOfActionPhase false none none
                   { body := .prim (.banishTopDeck .controller 1 false) }] } }
  let hero : CardDef :=
    { id := ⟨"simulation-next-action-hero"⟩
      front := { name := "Test next-action hero", types := [.hero], intellect := some 4
                 subtypes := if life == 20 then [.young] else [], life := some life
                 supertypes := [shadow, runeblade]
                 abilities := [.activated .action true {} [] none true { body := .nop }] } }
  let generic := actionCard "Test excluded generic action" false
  let eligible := actionCard "Test granted eligible action" attack tags
  let (withHero, source) ← placeCard (table [hero, token, generic, eligible] life) payer .hero hero
  let (withGeneric, excluded) ← placeInHand withHero payer generic
  let (withEligible, first) ← placeInHand withGeneric payer eligible
  let (withLater, second) ← placeInHand withEligible payer eligible
  let (ready, _) ← placeCard withLater payer .deck generic
  let activate : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let (announced, _) ← applyFrame ready activate
  let (paid, _) ← runEffect announced source [.prim (.createToken .controller token.id 1)]
  let resolving ← runActions paid passBoth
  let beforeBonus ← runActions resolving (play excluded :: passBoth)
  let eligiblePlay := (beforeBonus.characteristics first).any fun c =>
    c.supertypes.contains shadow || c.supertypes.contains runeblade
  let effect := if attack then
      Effect.grant (.nextCardPlayed CardFilter.attackAction) (.grantKeyword .goAgain) .thisTurn
    else .grant (.player .controller) .nextNonAttackActionGoAgain .thisTurn
  let (armed, _) ← if eligiblePlay then runEffect beforeBonus source [effect] else some (beforeBonus, [])
  let resolve (state : GameState) (id : ObjId) : Option GameState := do
    let played ← runActions state (play id :: passBoth)
    if attack then do
      let defending ← runActions played passBoth
      let hit ← damage defending
      runActions hit passBoth
    else some played
  let rewarded ← resolve armed first
  let later ← resolve rewarded second
  let start := { later with phase := .startPhase, pending := [.actionPhaseStart payer], turn := later.turn + 2 }
  let (opening, _) ← (advance 64 start []).toOption
  let [trigger] ← some opening.pendingTriggers | none
  let nextTurn ← runActions opening
    ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  return (paid.zone (.player payer .permanent)).length == 1 &&
    (paid.poolOf payer).actionPoints == 2 && (resolving.poolOf payer).actionPoints == 3 &&
    !(legalActions resolving).contains activate && (beforeBonus.poolOf payer).actionPoints == 2 &&
    (rewarded.poolOf payer).actionPoints == 2 && (later.poolOf payer).actionPoints == 1 &&
    later.activeEffects.isEmpty && (nextTurn.zone (.player payer .banished)).length == 1 &&
    (nextTurn.zone (.player payer .deck)).isEmpty && later.lifeOf payer == life &&
    later.lifeOf opponent == (if attack then 16 else 20)

#guard [40, 20].all fun life =>
  [[.class_ .runeblade], [.talent .shadow], [.class_ .runeblade, .talent .shadow]].all fun tags =>
    [true, false].all fun attack => heroScenario life tags attack == some true

-- MON155 checks successful play history and fires its arcane hit effect only
-- when the active link damaged the opposing hero.
private def swordScenario (fromBanished hit : Bool) : Option Bool := do
  let sword : CardDef :=
    { id := ⟨"simulation-banished-history-sword"⟩
      front := { name := "Test banished-history sword", types := [.weapon], subtypes := [.sword, .oneHanded]
                 power := some 1, abilities := [.activated .action true { resources := 1 } [] none false
                   { body := .prim .weaponAttack }] } }
  let utility := actionCard "Test prior action origin" false [] [.goAgain]
  let wall := actionCard "Test sword defender" false
  let (withSword, weapon) ← placeCard (table [sword, utility, wall]) payer .weapon sword
  let home := if fromBanished then ZoneKind.banished else .hand
  let (withAction, prior) ← placeCard withSword payer home utility
  let (withDecoy, _) ← placeCard withAction payer .banished utility
  let (ready, blocker) ← placeInHand withDecoy opponent wall
  let armed := if fromBanished then allowBanished ready prior else ready
  let (paid, events) ← (step 64 armed (play prior)).toOption
  let finished ← runActions paid passBoth
  let observed := historyFromBanishment events prior
  let bonus : ContinuousEffect :=
    { id := finished.nextTimestamp, source := weapon, controller := payer, target := .obj weapon
      op := .addPower 2, duration := .thisTurn, timestamp := ⟨finished.nextTimestamp⟩ }
  let powered := if observed then { finished with activeEffects := bonus :: finished.activeEffects } else finished
  let swing : Action := ⟨.player payer, .attackWeapon weapon⟩
  let defending ← runActions powered (swing :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let guarded ← if hit then some defending else runActions defending [⟨.player opponent, .defendCard blocker⟩]
  let struck ← damage guarded
  let struckLink ← struck.combat.bind CombatChain.activeLink?
  let (afterArcane, _) ← if struckLink.hit then
    runEffect struck weapon [.prim (.dealDamage .arcane (.seated opponent) (.const 1))]
    else some (struck, [])
  let closed ← runActions afterArcane (passBoth ++ passBoth)
  let amount : Nat := if fromBanished then 3 else 1
  return observed == fromBanished && linkAttackPower defending link == amount &&
    struckLink.hit == hit &&
    struck.lifeOf opponent == (if hit then 20 - amount else 20) &&
    afterArcane.arcaneDamageDealtTo payer opponent == (if hit then 1 else 0) &&
    afterArcane.lifeOf opponent == struck.lifeOf opponent - (if hit then 1 else 0) &&
    !(legalActions closed).contains swing &&
    objEffectivePower (closed.expireEffects .thisTurn) weapon == some 1

#guard [true, false].all fun fromBanished => [true, false].all fun hit =>
  swordScenario fromBanished hit == some true

-- MON156 optionally banishes a Blood Debt card from hand as part of the
-- announcement. Use its observed move to determine whether Go Again applies.
private def ursurScenario (fromBanished : Bool) (choice : Option Bool) : Option Bool := do
  let attack := actionCard "Test optional Blood Debt cost" true [] [.bloodDebt]
  let debt := actionCard "Test eligible discard cost" false [] [.bloodDebt]
  let unrelated := actionCard "Test ineligible hand card" false
  let home := if fromBanished then ZoneKind.banished else .hand
  let (withAttack, id) ← placeCard (table [attack, debt, unrelated]) payer home attack
  let (withDebt, payment) ← placeInHand withAttack payer debt
  let (ready, other) ← placeInHand withDebt payer unrelated
  let armed := if fromBanished then allowBanished ready id else ready
  let (announced, events) ← applyFrame armed (play id)
  let [layer] ← some (announced.zone .stack) | none
  let chosen := choice.map fun eligible => if eligible then payment else other
  let filter := { CardFilter.any with keywords := [.bloodDebt] }
  let valid (card : ObjId) := (announced.zone (.player payer .hand)).contains card &&
    (announced.objectFace? card).any (cardFaceMatches filter)
  if !chosen.all valid then
    return choice == some false && !valid other && valid payment
  else
    let (paid, es) ← if let some card := chosen then
      runEffect announced layer [.prim (.banish (.declared card) false)]
      else (advance 64 announced []).toOption
    let moved := es.any fun
      | .moved fromId _ (.player owner .hand) (.player dest .banished) =>
        owner == payer && dest == payer && fromId == payment
      | _ => false
    let attacking ← runActions paid passBoth
    let link ← attacking.combat.bind CombatChain.activeLink?
    let source ← link.attack
    let modified := if moved then
      applyChainLinkMod attacking payer source [] (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink
      else attacking
    let defending ← runActions modified passBoth
    let hit ← damage defending
    let resolved ← runActions hit passBoth
    let ended ← (microStep { resolved with pending := [.endPhaseStart payer] }).map Prod.fst
    return historyFromBanishment events id == fromBanished && moved == chosen.isSome &&
      linkHasKeyword defending link .bloodDebt && hit.lifeOf opponent == 18 &&
      (resolved.poolOf payer).actionPoints == (if moved then 3 else 2) &&
      (resolved.zone (.player payer .banished)).length == (if moved then 1 else 0) &&
      ended.lifeOf payer == (if moved then 19 else 20)

#guard [true, false].all fun fromBanished =>
  [none, some false, some true].all fun choice => ursurScenario fromBanished choice == some true


-- MON157 tracks the first play of each action type, including prior plays
-- from hand. A qualifying play from banishment can target either hero.
private def crossroadsScenario (priorAttackFromHand priorNonAttackFromHand targetSelf : Bool)
    (playedAura : Bool := false) : Option Bool := do
  let aura := FabCards.MON.MON_157_Y
  let attack := actionCard "Test aura attack type" true [] [.goAgain]
  let utility := actionCard "Test aura non-attack type" false [] [.goAgain]
  let initial := table [aura, attack, utility]
  let (ready, source) ← if playedAura then do
    let (holding, card) ← placeInHand initial payer aura
    let resolved ← runActions holding (play card :: passBoth)
    let [source] ← some (resolved.zone (.player payer .permanent)) | none
    some (resolved, source)
    else placeCard initial payer .permanent aura
  let target := if targetSelf then payer else opponent
  let playType (state : GameState) (history : List Bool) (isAttack fromBanished : Bool) :
      Option (GameState × List Bool) := do
    let home := if fromBanished then ZoneKind.banished else .hand
    let (holding, id) ← placeCard state payer home (if isAttack then attack else utility)
    let armed := if fromBanished then allowBanished holding id else holding
    let (paid, events) ← (step 64 armed (play id)).toOption
    let qualifies := (paid.locate source).isSome && fromBanished && !history.contains isAttack
    if historyFromBanishment events id != fromBanished ||
        paid.pendingTriggers.length != (if qualifies then 1 else 0) then none else do
    let withDamage ← if qualifies then do
      let [trigger] := paid.pendingTriggers | none
      runActions paid ([⟨.player payer, .pickTriggerStart payer⟩,
        ⟨.player payer, .pickTrigger trigger.id (some target)⟩] ++ passBoth)
      else some paid
    let afterLoss ← if qualifies && targetSelf then resolveSingleTrigger withDamage else some withDamage
    let resolving ← runActions afterLoss passBoth
    let resolved ← if isAttack then do
      let defending ← runActions resolving passBoth
      let hit ← damage defending
      runActions hit (passBoth ++ passBoth)
      else some resolving
    return (resolved, isAttack :: history)
  let (attackFirst, history) ← playType ready (if playedAura then [false] else []) true (!priorAttackFromHand)
  let (attackSecond, history) ← playType attackFirst history true true
  let (utilityFirst, history) ← playType attackSecond history false (!priorNonAttackFromHand)
  let (finished, _) ← playType utilityFirst history false true
  let count : Nat := (if priorAttackFromHand then 0 else 1) +
    (if priorNonAttackFromHand || playedAura then 0 else 1)
  let expected := if targetSelf then min 1 count else count
  return finished.arcaneDamageDealtTo payer target == expected &&
    finished.lifeOf opponent == 16 - (if targetSelf then 0 else expected) &&
    finished.lifeOf payer == 20 - (if targetSelf then expected else 0) &&
    (finished.locate source).isSome == !(targetSelf && 0 < expected)

#guard [true, false].all fun priorAttackFromHand =>
  [true, false].all fun priorNonAttackFromHand => [true, false].all fun own =>
    crossroadsScenario priorAttackFromHand priorNonAttackFromHand own == some true

#guard crossroadsScenario false false false true == some true

private def crossroadsEndScenario (ownTurn hidden : Bool) : Option Bool := do
  let aura := FabCards.MON.MON_157_Y
  let debt := actionCard "Test end-phase debt" true [] [.bloodDebt]
  let (withAura, source) ← placeCard (table [aura, debt]) payer .permanent aura
  let (withDebt, id) ← placeCard withAura payer .banished debt
  let ready := updateSingleObject withDebt id (fun o => { o with faceDown := hidden })
  let turnPlayer := if ownTurn then payer else opponent
  let setup := { ready with active := some turnPlayer, pending := [.endPhaseStart turnPlayer] }
  let (ended, endingEvents) ← (advance 64 setup []).toOption
  let loses := ended.lifeOf payer < ready.lifeOf payer
  let afterLoss ← if loses then do
    let [trigger] := ended.pendingTriggers | none
    runActions ended [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
    else some ended
  return loses == (ownTurn && !hidden) && (afterLoss.locate source).isNone == loses &&
    endingEvents.contains (.lifeLost payer 1) == loses &&
    !(legalActions ended).contains ⟨.player payer, .pass⟩

#guard [true, false].all fun ownTurn => [true, false].all fun hidden =>
  crossroadsEndScenario ownTurn hidden == some true

-- An explicit life loss and damage that passes prevention can both break the
-- aura, but only on its controller's turn.
private def crossroadsLossScenario (kind : Option DamageKind) (ownTurn prevent : Bool) :
    Option Bool := do
  let aura := FabCards.MON.MON_157_Y
  let turnPlayer := if ownTurn then payer else opponent
  let initial := { table [aura] with active := some turnPlayer }
  let (arena, source) ← placeCard initial payer .permanent aura
  let shielded := if prevent then
    (execPrim arena payer source [] (.preventNextDamage .controller (.const 1) .thisTurn kind)).1
    else arena
  let effect := match kind with
    | some damage => Prim.dealDamage damage .controller (.const 1)
    | none => Prim.loseLife .controller (.const 1)
  let work := { shielded with
    pending := [.run payer source false [] [.prim effect], .flushTriggers, .priority turnPlayer 0] }
  let (settled, events) ← (advance 64 work []).toOption
  let loses := !(prevent && kind.isSome)
  let breaks := loses && ownTurn
  let finished ← if breaks then resolveSingleTrigger settled else some settled
  return settled.pendingTriggers.length == (if breaks then 1 else 0) &&
    settled.lifeOf payer == (if loses then 19 else 20) &&
    events.contains (.lifeLost payer 1) == kind.isNone && (finished.locate source).isNone == breaks

#guard [none, some .arcane, some .physical].all fun kind =>
  [true, false].all fun ownTurn => [true, false].all fun prevent =>
    crossroadsLossScenario kind ownTurn prevent == some true

private inductive BanishChoice where
  | none | one | differentTypes | twoAttacks | attackAndInstant | otherOwner | repeated
  deriving BEq

-- MON158 accepts zero, one or two distinct cards from the same opposing
-- graveyard. Arcane damage requires one attack and one non-attack action.
private def invertScenario (choice : BanishChoice) (fromBanished : Bool) : Option Bool := do
  let spell : CardDef :=
    { id := ⟨"simulation-opposing-graveyard-instant"⟩
      front := { name := "Test opposing graveyard instant", types := [.instant], keywords := [.bloodDebt]
                 cost := some { resources := 1 } } }
  let attack := actionCard "Test attack graveyard selection" true
  let utility := actionCard "Test non-attack graveyard selection" false
  let (withSpell, id) ← placeCard (table [spell, attack, utility]) payer
    (if fromBanished then .banished else .hand) spell
  let (withAttack, first) ← placeCard withSpell opponent .graveyard attack
  let (withSecond, second) ← placeCard withAttack opponent .graveyard attack
  let (withUtility, action) ← placeCard withSecond opponent .graveyard utility
  let (withInstant, instant) ← placeCard withUtility opponent .graveyard spell
  let (ready, own) ← placeCard withInstant payer .graveyard utility
  let selected := match choice with
    | .none => []
    | .one => [first]
    | .differentTypes => [first, action]
    | .twoAttacks => [first, second]
    | .attackAndInstant => [first, instant]
    | .otherOwner => [first, own]
    | .repeated => [first, first]
  let graveyard := ready.zone (.player opponent .graveyard)
  let valid := selected == selected.eraseDups && selected.length ≤ 2 && selected.all graveyard.contains
  if !valid then return choice == .otherOwner || choice == .repeated else
    let armed := if fromBanished then allowBanished ready id else ready
    let (paid, es) ← (step 64 armed (play id)).toOption
    let [source] ← some (paid.zone .stack) | none
    let effects := selected.map fun card => Effect.prim (.banish (.declared card) false)
    let (banished, movements) ← runEffect paid source effects
    let moved := movements.filterMap fun
      | .banished player card false _ => if player == opponent then banished.characteristics card else none
      | _ => none
    let qualifies := moved.any (fun c => c.types.contains .action && c.subtypes.contains .attack) &&
      moved.any (fun c => c.types.contains .action && !c.subtypes.contains .attack)
    let effect := if qualifies then Effect.prim (.dealDamage .arcane (.seated opponent) (.const 2)) else .nop
    let (withDamage, _) ← runEffect banished source [effect]
    let resolved ← runActions withDamage passBoth
    return historyFromBanishment es id == fromBanished && qualifies == (choice == .differentTypes) &&
      moved.length == selected.length && resolved.arcaneDamageDealtTo payer opponent ==
        (if qualifies then 2 else 0) && resolved.lifeOf opponent == (if qualifies then 18 else 20) &&
      (resolved.zone (.player opponent .graveyard)) == graveyard.filter (!selected.contains ·) &&
      (resolved.zone (.player payer .graveyard)).contains own &&
      (resolved.poolOf payer).actionPoints == 3 && (resolved.poolOf payer).resources == 4

#guard [.none, .one, .differentTypes, .twoAttacks, .attackAndInstant, .otherOwner, .repeated].all fun choice =>
  [true, false].all fun fromBanished => invertScenario choice fromBanished == some true

end FabTest.MonRunebladeOriginSimulations
