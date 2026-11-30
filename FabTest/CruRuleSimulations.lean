module

import Fab.Engine.Step
meta import Fab.Engine.Step

/-!
# Crucible of War rule simulations

The scenarios use synthetic objects to check individual rule interactions against the
Lean interpreter. Collector numbers identify the source of each scenario.
-/

namespace FabTest.CruRuleSimulations

open Fab

private def payer : PlayerId := ⟨0⟩
private def opponent : PlayerId := ⟨1⟩

private def payment : CardDef :=
  { id := ⟨"simulation-payment"⟩
    front := { name := "One-resource action", types := [.action]
               cost := some { actionPoints := 1, resources := 1 } } }

private def token : CardDef :=
  { id := ⟨"simulation-token"⟩
    front := { name := "Test aura", types := [.token], subtypes := [.aura] } }

-- CRU000 motivates a triggered effect generated during payment (CR 1.14.3, 6.6, 8.6.3).
private def resource (abilities : List Ability) : CardDef :=
  { id := ⟨"simulation-resource"⟩
    front := { name := "Three-resource card", types := [.resource], color := some .blue
               pitch := some 3, abilities := abilities } }

private def placeCard (state : GameState) (player : PlayerId) (zone : ZoneKind) (card : CardDef) :
    Option (GameState × ObjId) :=
  addObject state (.player player zone)
    { kind := .card ⟨state.nextId⟩ card.id, owner := player, controller := player
      timestamp := ⟨0⟩ } .top

private def placeInHand (state : GameState) (player : PlayerId) (card : CardDef) :
    Option (GameState × ObjId) :=
  placeCard state player .hand card

private def runActions (state : GameState) (actions : List Action) : Option GameState :=
  actions.foldlM (fun current action => ((step 64 current action).toOption).map Prod.fst) state

private def payWith (pitchedCard : CardDef) : Option GameState := do
  let state : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[payment, pitchedCard, token]⟩
      turn := 2, turnOrder := [payer, opponent], active := some payer
      phase := .actionPhase, pending := [.priority payer 0] }
  let ready := ((state.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }
  let (withResource, pitchId) ← placeInHand ready payer pitchedCard
  let (withAction, actionId) ← placeInHand withResource payer payment
  runActions withAction
    [⟨.player payer, .playCard actionId⟩, ⟨.player payer, .pitchCard pitchId⟩]

private def pitchTriggerCreatesOneToken : Option Bool := do
  let triggered := resource
    [.triggered .onPitch false none none { body := .prim (.createToken .controller token.id 1) }]
  let paid ← payWith triggered
  let queued ← paid.pendingTriggers.head?
  let resolved ← runActions paid
    [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger queued.id⟩,
     ⟨.player payer, .pass⟩, ⟨.player opponent, .pass⟩]
  let arena := Zone.player payer .permanent
  let created ← (resolved.zone arena).head?
  return paid.pendingTriggers.length == 1 &&
    (paid.zone arena).isEmpty &&
    (resolved.zone arena).length == 1 &&
    (resolved.obj? created).any (fun obj =>
      obj.kind == .token token.id && obj.controller == payer) &&
    (resolved.zone (.player opponent .permanent)).isEmpty &&
    resolved.pendingTriggers.isEmpty &&
    (paid.poolOf payer).resources == 2 && (resolved.poolOf payer).resources == 2

#guard pitchTriggerCreatesOneToken == some true
#guard (payWith (resource [])).any fun paid =>
  paid.pendingTriggers.isEmpty && (paid.zone (.player payer .permanent)).isEmpty &&
    (paid.poolOf payer).resources == 2

-- CRU002 motivates scaling stage 7 base power before a previously fixed stage 8 bonus
-- (CR 6.3.2g, 6.3.2h).
private def dieResultPower (face : CardFace) (bonus : Int) (roll : Fin 6) :
    Option Int × Option Int × Nat :=
  let id : ObjId := ⟨1⟩
  let obj : Object :=
    { kind := .card ⟨1⟩ ⟨"simulation-power"⟩, owner := payer, controller := payer
      timestamp := ⟨0⟩ }
  let additive : ContinuousEffect :=
    { id := 1, source := id, controller := payer, target := .obj id
      op := .addPower bonus, timestamp := ⟨1⟩ }
  let before := evalCharacteristics [additive] obj face id
  let scaling : List ContinuousEffect :=
    match before.basePower with
    | some value =>
      if face.hasType .action && face.hasSubtype .attack && decide (6 ≤ value) then
        let scaled := if roll.val < 4 then value / 2 else value * 2
        [{ additive with id := 2, op := .setBasePower scaled, timestamp := ⟨2⟩ }]
      else []
    | none => []
  let (after, applied) := evalCharacteristicsWithSteps (additive :: scaling) obj face id
  (after.basePower, after.power, applied)

private def attack (power : Int) : CardFace :=
  { name := "Test attack", types := [.action], subtypes := [.attack], power := some power }

-- Internal indices 0 through 5 represent the six faces numbered 1 through 6.
#guard (List.finRange 6).map (dieResultPower (attack 7) 2) ==
  [(some 3, some 5, 2), (some 3, some 5, 2), (some 3, some 5, 2),
   (some 3, some 5, 2), (some 14, some 16, 2), (some 14, some 16, 2)]

-- The official example fixes the +6 bonus before the roll changes the base power.
#guard dieResultPower (attack 6) 6 0 == (some 3, some 9, 2)
#guard dieResultPower (attack 6) 6 5 == (some 12, some 18, 2)
#guard dieResultPower (attack 5) 2 5 == (some 5, some 7, 1)
#guard dieResultPower { attack 7 with types := [.weapon], subtypes := [.claw] } 2 5 ==
  (some 7, some 9, 1)
#guard dieResultPower { attack 7 with power := none } 2 5 == (none, none, 1)

private structure DiscardObservation where
  turn : Nat
  player : PlayerId
  power : Int

private def observeDiscards (state : GameState) (events : List Event) : List DiscardObservation :=
  events.filterMap fun
    | .discarded player id => do
      let power ← (state.characteristics id).bind (·.power)
      return { turn := state.turn, player, power }
    | _ => none

private def hasQualifyingDiscard (turn : Nat) (player : PlayerId)
    (history : List DiscardObservation) : Bool :=
  history.any fun entry =>
    entry.turn == turn && entry.player == player && decide (6 ≤ entry.power)

-- CRU004/005 motivate a condition over the controller's entire current-turn discard history
-- and granting a keyword to the resulting attack (CR 8.5.5, 8.3.5).
private def discardGrantsGoAgain (state : GameState) (player : PlayerId)
    (history : List DiscardObservation) : Bool :=
  let eligible := hasQualifyingDiscard state.turn player history
  let link : ChainLink :=
    { linkId := ⟨1⟩, attacker := player, defender := opponent
      attackLki := captureLki state ⟨0⟩ player
      grantedKeywords := if eligible then [.goAgain] else [] }
  linkHasKeyword state link .goAgain

private def discardHistoryScenario : Option Bool := do
  let high : CardDef := { id := ⟨"simulation-discard-six"⟩, front := attack 6 }
  let low : CardDef := { id := ⟨"simulation-discard-five"⟩, front := attack 5 }
  let state : GameState := { config := GameConfig.ccDuel, cards := ⟨[high, low]⟩, turn := 3 }
  let (holdingHigh, highId) ← placeInHand state payer high
  let (holdingBoth, lowId) ← placeInHand holdingHigh payer low
  let (discardedHigh, _, highEvents) ← discardOne holdingBoth payer highId
  let (discardedBoth, _, lowEvents) ← discardOne discardedHigh payer lowId
  let highHistory := observeDiscards discardedHigh highEvents
  let lowHistory := observeDiscards discardedBoth lowEvents
  let history := highHistory ++ lowHistory
  let hand := Zone.player payer .hand
  let graveyard := Zone.player payer .graveyard
  let (plainMove, plainId) ← moveRuleObj holdingBoth highId graveyard .top false
  let moveEvents := ruleMoveEvents holdingBoth highId plainId hand graveyard
  let moveHistory := observeDiscards plainMove moveEvents
  return highHistory.length == 1 && lowHistory.length == 1 &&
    discardGrantsGoAgain discardedBoth payer history &&
    !(discardGrantsGoAgain discardedBoth payer lowHistory) &&
    !(discardGrantsGoAgain discardedBoth opponent history) &&
    !(discardGrantsGoAgain { discardedBoth with turn := 4 } payer history) &&
    moveHistory.isEmpty && !(discardGrantsGoAgain plainMove payer moveHistory)

#guard discardHistoryScenario == some true

-- CRU006 motivates the ordering of a destruction cost, draw, and random discard
-- (CR 5.2.2, 8.3.5, 8.3.8, 8.5.5).
private def drawThenRandomDiscard : Option Bool := do
  let equipment : CardDef :=
    { id := ⟨"simulation-draw-discard"⟩
      front := { name := "Test head equipment", types := [.equipment], subtypes := [.head]
                 keywords := [.arcaneBarrier 2]
                 abilities := [.activated .action false { actionPoints := 1, resources := 0 }
                   [{ cost := .destroySelf }] none true
                   { body := .seqL [.prim (.draw .controller (.const 1)),
                                     .prim (.discardRandom .controller (.const 1))] }] } }
  let top : CardDef := { id := ⟨"simulation-top"⟩, front := attack 4 }
  let state : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[equipment, payment, top]⟩
      turn := 2, turnOrder := [payer, opponent], active := some payer
      phase := .actionPhase, pending := [.priority payer 0] }
  let ready := ((state.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }
  let hand := Zone.player payer .hand
  let deck := Zone.player payer .deck
  let head := Zone.player payer .head
  let graveyard := Zone.player payer .graveyard
  let (holding, held) ← placeInHand ready payer payment
  let (prepared, _) ← addObject holding deck
    { kind := .card ⟨holding.nextId⟩ top.id, owner := payer, controller := payer
      timestamp := ⟨0⟩ } .top
  let (equipped, worn) ← addObject prepared head
    { kind := .card ⟨prepared.nextId⟩ equipment.id, owner := payer, controller := payer
      timestamp := ⟨0⟩ } .top
  let paid ← runActions equipped [⟨.player payer, .activateAbility worn 0 none⟩]
  let awaiting ← runActions paid [⟨.player payer, .pass⟩, ⟨.player opponent, .pass⟩]
  let drawn ← (awaiting.zone hand).find? fun id => (awaiting.cardDefOf? id).any (·.id == top.id)
  let keptOriginal ← runActions awaiting [⟨.chance, .shuffleOrder [drawn, held]⟩]
  let keptDrawn ← runActions awaiting [⟨.chance, .shuffleOrder [held, drawn]⟩]
  let inGraveyard (s : GameState) (card : CardId) :=
    (s.zone graveyard).any fun id => (s.cardDefOf? id).any (·.id == card)
  return (arcaneBarrierEffects equipped payer).map (·.action) == [.arcaneBarrierPrevent 2] &&
    (arcaneBarrierEffects paid payer).isEmpty && (paid.zone head).isEmpty &&
    inGraveyard paid equipment.id && (paid.zone deck).length == 1 &&
    (paid.poolOf payer).actionPoints == 0 &&
    awaiting.pending.head? == some (.chanceShuffle hand) && (awaiting.zone deck).isEmpty &&
    keptOriginal.zone hand == [held] && inGraveyard keptOriginal top.id &&
    keptDrawn.zone hand == [drawn] && inGraveyard keptDrawn payment.id &&
    (keptOriginal.poolOf payer).actionPoints == 1 && (keptDrawn.poolOf payer).actionPoints == 1

#guard drawThenRandomDiscard == some true

-- CRU007 motivates a repeat effect whose natural limit can be defeat on an empty deck
-- (CR 4.5.1, 4.5.3a, 8.5.27b).
private def repeatDeckSearch (source : ObjId) : Nat → GameState → Option GameState
  | 0, state => if state.result.isSome then some state else none
  | remaining + 1, state => do
    let (banished, events, _) :=
      execPrim state payer source [] (.banishTopDeck .controller 1 false)
    let (paid, _, _) := execPrim banished payer source [] (.loseLife .controller (.const 1))
    if paid.result.isSome then return paid
    let matchId := events.findSome? fun
      | .banished _ id false =>
        if (paid.characteristics id).any (·.power.any (fun p => decide (6 ≤ p))) then
          some id
        else none
      | _ => none
    match matchId with
    | some id => (moveRuleObj paid id (.player payer .hand) .top false).map Prod.fst
    | none => repeatDeckSearch source remaining paid

private def graveyardSearch (life : Int) (deckCards : List CardDef) (origin : Zone) :
    Option GameState := do
  let start : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨payment :: deckCards⟩
      turnOrder := [payer, opponent], active := some payer, phase := .actionPhase }
  let deck := Zone.player payer .deck
  let ready := (start.setLife payer life).setLife opponent 20
  let withDeck ← deckCards.foldlM (fun state card =>
    let obj : Object :=
      { kind := .card ⟨state.nextId⟩ card.id, owner := payer, controller := payer
        timestamp := ⟨0⟩ }
    (addObject state deck obj .bottom).map Prod.fst) ready
  let (prepared, source) ← addObject withDeck origin
    { kind := .card ⟨withDeck.nextId⟩ payment.id, owner := payer, controller := payer
      timestamp := ⟨0⟩ } .top
  let graveyard := Zone.player payer .graveyard
  let (moved, destination) ← moveRuleObj prepared source graveyard .top false
  let events := ruleMoveEvents prepared source destination origin graveyard
  if events.any (fun
      | .moved _ id src dst =>
        id == destination && src != .combatChain && src != dst && dst == graveyard
      | _ => false) then
    repeatDeckSearch destination (moved.lifeOf payer).toNat moved
  else return moved

private def repeatDeckSearchScenario : Option Bool := do
  let low : CardDef := { id := ⟨"simulation-search-low"⟩, front := attack 5 }
  let blank : CardDef := { id := ⟨"simulation-search-blank"⟩, front := payment.front }
  let threshold : CardDef := { id := ⟨"simulation-search-threshold"⟩, front := attack 6 }
  let later : CardDef := { id := ⟨"simulation-search-later"⟩, front := attack 7 }
  let deckCards := [low, blank, threshold, later]
  let hand := Zone.player payer .hand
  let deck := Zone.player payer .deck
  let banished := Zone.player payer .banished
  let found ← graveyardSearch 5 deckCards hand
  let empty ← graveyardSearch 3 [] hand
  let lethal ← graveyardSearch 1 [threshold, later] hand
  let fromCombat ← graveyardSearch 5 deckCards .combatChain
  let ids (state : GameState) (zone : Zone) :=
    (state.zone zone).filterMap (fun id => (state.cardDefOf? id).map (·.id))
  return found.lifeOf payer == 2 && ids found hand == [threshold.id] &&
    ids found banished == [blank.id, low.id] && ids found deck == [later.id] &&
    empty.lifeOf payer == 0 && empty.result == some (.won [opponent]) &&
    lethal.lifeOf payer == 0 && lethal.result == some (.won [opponent]) &&
    ids lethal banished == [threshold.id] && (lethal.zone hand).isEmpty &&
    ids lethal deck == [later.id] &&
    fromCombat.lifeOf payer == 5 && ids fromCombat deck == deckCards.map (·.id)

#guard repeatDeckSearchScenario == some true

-- CRU008 motivates two distinct discard conditions: turn history at attack time and the
-- reason for a specific discard at payment time (CR 5.1.9, 6.6, 8.5.5, 8.5.10).
private def intimidateOpponent (state : GameState) (source : ObjId) : GameState :=
  (execPrim state payer source [] (.intimidate .opposingHero)).1

private def attackAfterDiscard (state : GameState) (source : ObjId) (link : ChainLink)
    (history : List DiscardObservation) : GameState × ChainLink :=
  if hasQualifyingDiscard state.turn payer history then
    (intimidateOpponent state source, { link with powerBonus := link.powerBonus + 2 })
  else (state, link)

private def discardForAttack (state : GameState) (source : ObjId) (events : List Event)
    (paidFor : Option CardFace) : GameState :=
  let discarded := events.contains (.discarded payer source)
  let bruteAttack := paidFor.any fun face =>
    face.hasType .action && face.hasSubtype .attack && face.supertypes.contains (.class_ .brute)
  if discarded && bruteAttack then intimidateOpponent state source else state

private def attackAndPaymentDiscardScenario : Option Bool := do
  let actor : CardDef := { id := ⟨"simulation-discard-trigger"⟩, front := attack 6 }
  let state : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[actor, payment]⟩, turn := 3
      turnOrder := [payer, opponent], active := some payer, phase := .actionPhase }
  let ready := (state.setLife payer 20).setLife opponent 20
  let (holding, source) ← placeInHand ready payer actor
  let (prepared, defendingCard) ← placeInHand holding opponent payment
  let (discarded, moved, events) ← discardOne prepared payer source
  let history := observeDiscards discarded events
  let (withAttack, attackId) ← addObject discarded .combatChain
    { kind := .card ⟨discarded.nextId⟩ actor.id, owner := payer, controller := payer
      timestamp := ⟨0⟩ } .top
  let link : ChainLink :=
    { linkId := ⟨1⟩, attacker := payer, defender := opponent, attack := some attackId
      attackLki := captureLki withAttack attackId payer }
  let (attacking, modified) := attackAfterDiscard withAttack attackId link history
  let (followingTurn, followingLink) :=
    attackAfterDiscard { withAttack with turn := 4 } attackId link history
  let brute : CardFace := { attack 6 with supertypes := [.class_ .brute] }
  let fromCost := discardForAttack discarded moved events (some brute)
  let noCost := discardForAttack discarded moved events none
  let otherClass := discardForAttack discarded moved events (some (attack 6))
  let nonAttack := discardForAttack discarded moved events (some { brute with subtypes := [] })
  let otherCard := discardForAttack discarded defendingCard events (some brute)
  let hand := Zone.player opponent .hand
  let banished := Zone.player opponent .banished
  let intimidated (result : GameState) :=
    (result.zone hand).isEmpty && (result.zone banished).length == 1 &&
    ((result.zone banished).head?.bind result.obj?).any (·.faceDown) &&
    result.delayedTriggers.length == 1
  return linkAttackPower attacking modified == 8 && intimidated attacking &&
    linkAttackPower followingTurn followingLink == 6 &&
    followingTurn.zone hand == [defendingCard] &&
    intimidated fromCost && [noCost, otherClass, nonAttack, otherCard].all
      (fun unchanged => unchanged.zone hand == [defendingCard])

#guard attackAndPaymentDiscardScenario == some true

-- CRU009 motivates selecting up to half a die result's worth of public items.
private def itemLimit (state : GameState) (roll : Fin 6) : Nat :=
  (evalNumExpr state payer [(⟨0⟩, Int.ofNat (roll.val + 1))] (.halfRoundDown ⟨0⟩)).toNat

private def destroyChosenItems (state : GameState) (roll : Fin 6) (chosen : List ObjId) :
    Option GameState := do
  if chosen.length > itemLimit state roll || chosen.eraseDups.length != chosen.length then none
  else
    let available := ((installedArenaZones state).flatMap state.zone).filter fun id =>
      (state.obj? id).any (fun obj => !obj.faceDown) &&
        (state.characteristics id).any (fun face => face.subtypes.contains .item)
    if !chosen.all (available.contains ·) then none else
      let (destroyed, _) := destroyManyObjs state chosen
      some (execPrim destroyed payer ⟨0⟩ [] (.gainAP .controller (.const 1))).1

private def selectItemsAfterRoll : Option Bool := do
  let item : CardDef :=
    { id := ⟨"simulation-destroy-item"⟩
      front := { name := "Test item", types := [.action], subtypes := [.item] } }
  let armor : CardDef :=
    { id := ⟨"simulation-not-item"⟩
      front := { name := "Test armor", types := [.equipment], subtypes := [.head] } }
  let start : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[item, armor]⟩, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent] }
  let (one, own) ← placeCard start payer .permanent item
  let (two, other) ← placeCard one opponent .permanent item
  let (three, extra) ← placeCard two opponent .permanent item
  let (wearing, helmet) ← placeCard three opponent .head armor
  let (board, hiddenItem) ← placeInHand wearing opponent item
  let declined ← destroyChosenItems board 5 []
  let belowLimit ← destroyChosenItems board 5 [other]
  let acrossOwners ← destroyChosenItems board 3 [own, other]
  let atLimit ← destroyChosenItems board 5 [own, other, extra]
  let graveyardCount (state : GameState) (player : PlayerId) :=
    (state.zone (.player player .graveyard)).length
  return (List.finRange 6).map (itemLimit board) == [0, 1, 1, 2, 2, 3] &&
    (destroyChosenItems board 0 [own]).isNone && (destroyChosenItems board 2 [own, other]).isNone &&
    (destroyChosenItems board 5 [own, own]).isNone &&
    (destroyChosenItems board 5 [helmet]).isNone &&
    (destroyChosenItems board 5 [hiddenItem]).isNone &&
    declined.zone (.player opponent .permanent) == [extra, other] &&
    graveyardCount belowLimit opponent == 1 && graveyardCount belowLimit payer == 0 &&
    graveyardCount acrossOwners payer == 1 && graveyardCount acrossOwners opponent == 1 &&
    graveyardCount atLimit payer == 1 && graveyardCount atLimit opponent == 2 &&
    [declined, belowLimit, acrossOwners, atLimit].all (fun result =>
      result.zone (.player opponent .head) == [helmet] && (result.poolOf payer).actionPoints == 1)

#guard selectItemsAfterRoll == some true

private def passBoth : List Action := [⟨.player payer, .pass⟩, ⟨.player opponent, .pass⟩]

private def grantActiveAttack (state : GameState) (keyword : KeywordInst) : GameState :=
  { state with combat := state.combat.map fun chain =>
    chain.updateActiveLink fun link =>
      { link with grantedKeywords := keyword :: link.grantedKeywords } }

-- CRU010–012 motivate testing a random play cost separately from a defender-count condition
-- at combat resolution (CR 5.1.9, 7.6, 8.3.5).
private def discardAttack (power : Int) (resources : Nat) (keywords : List KeywordInst) : CardDef :=
  { id := ⟨"simulation-attack-with-discard-cost"⟩
    front := { attack power with
      defense := some 3, keywords := keywords
      cost := some { actionPoints := 1, resources := resources }
      playEffect := some { extraCosts := [{ cost := .discardRandom 1 }] } } }

private def finishDefenderCountAttack (state : GameState) : Option GameState := do
  let defended ← runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let link ← defended.combat.bind CombatChain.activeLink?
  let id ← link.attack
  let eligible := evalCondition defended payer id false (.defendedByFewerNonEquip 2)
  runActions (if eligible then grantActiveAttack defended .goAgain else defended) passBoth

private def ordinaryDefender : CardDef :=
  { id := ⟨"simulation-ordinary-defense"⟩, front := { attack 2 with defense := some 2 } }

private def armorDefender : CardDef :=
  { id := ⟨"simulation-armor-defense"⟩
    front := { name := "Test equipment", types := [.equipment], subtypes := [.head]
               defense := some 1 } }

private def discardCostAndDefenderCount (power : Int) : Option Bool := do
  let attacker := discardAttack power 2 []
  let start : GameState :=
    { config := GameConfig.ccDuel
      cards := ⟨[attacker, payment, ordinaryDefender, armorDefender]⟩, turn := 2
      turnOrder := [payer, opponent], active := some payer, phase := .actionPhase
      pending := [.priority payer 0] }
  let ready := ((start.setLife payer 20).setLife opponent 20).setPool payer
    { actionPoints := 1, resources := 3 }
  let (withAttack, attackerId) ← placeInHand ready payer attacker
  let (withDiscard, paymentId) ← placeInHand withAttack payer payment
  let (withReserve, reserveId) ← placeInHand withDiscard payer ordinaryDefender
  let (withArmor, armorId) ← placeCard withReserve opponent .head armorDefender
  let (withFirst, first) ← placeInHand withArmor opponent ordinaryDefender
  let (equipped, second) ← placeInHand withFirst opponent ordinaryDefender
  let announce : Action := ⟨.player payer, .playCard attackerId⟩
  let rolledBack ← runActions withAttack [announce]
  let picking ← runActions equipped [announce]
  let resolving ← runActions picking [⟨.chance, .shuffleOrder [paymentId, reserveId]⟩]
  let otherChoice ← runActions picking [⟨.chance, .shuffleOrder [reserveId, paymentId]⟩]
  let defending ← runActions resolving (passBoth ++ passBoth)
  let defend (id : ObjId) : Action := ⟨.player opponent, .defendCard id⟩
  let armored ← runActions defending [defend armorId]
  let mixed ← runActions armored [defend first]
  let twoCards ← runActions mixed [defend second]
  let unblocked ← finishDefenderCountAttack defending
  let armorOnly ← finishDefenderCountAttack armored
  let oneCard ← finishDefenderCountAttack mixed
  let two ← finishDefenderCountAttack twoCards
  let graveyard := Zone.player payer .graveyard
  let paidCost := (defending.zone graveyard).any fun id =>
    (defending.cardDefOf? id).any (·.id == payment.id)
  let results := [unblocked, armorOnly, oneCard, two]
  let actionPoints := results.map (fun s => (s.poolOf payer).actionPoints)
  let hand := Zone.player payer .hand
  let activePower := (defending.combat.bind CombatChain.activeLink?).map (linkAttackPower defending)
  return rolledBack.zone hand == [attackerId] && (rolledBack.zone .stack).isEmpty &&
    rolledBack.poolOf payer == withAttack.poolOf payer &&
    picking.pending.head? == some (.chanceShuffle hand) &&
    defending.zone hand == [reserveId] && otherChoice.zone hand == [paymentId] &&
    paidCost && activePower == some power.toNat && (defending.poolOf payer).resources == 1 &&
    (defending.poolOf payer).actionPoints == 0 &&
    actionPoints == [1, 1, 1, 0]

#guard ([7, 6, 5] : List Int).all fun power => discardCostAndDefenderCount power == some true

private def attackFollowingDiscard (power discardedPower : Int) (cost : Nat) :
    Option (GameState × List DiscardObservation) := do
  let attacker : CardDef :=
    { id := ⟨"simulation-history-attack"⟩
      front := { attack power with
        cost := some { actionPoints := 1, resources := cost }, defense := some 3 } }
  let discarded : CardDef :=
    { id := ⟨"simulation-history-cost"⟩, front := attack discardedPower }
  let state : GameState :=
    { config := GameConfig.ccDuel
      cards := ⟨[attacker, discarded, ordinaryDefender, armorDefender]⟩
      turn := 3, turnOrder := [payer, opponent], active := some payer, phase := .actionPhase
      pending := [.priority payer 0] }
  let ready := ((state.setLife payer 20).setLife opponent 20).setPool payer
    { actionPoints := 1, resources := cost }
  let (holding, card) ← placeInHand ready payer discarded
  let (afterDiscard, _, events) ← discardOne holding payer card
  let history := observeDiscards afterDiscard events
  let (beforeAttack, id) ← placeInHand afterDiscard payer attacker
  let announce : Action := ⟨.player payer, .playCard id⟩
  let defending ← runActions beforeAttack (announce :: (passBoth ++ passBoth))
  return (defending, history)

-- CRU013–015 motivate applying a discard-gated defense restriction (CR 7.3.2, 8.3.4).
private def discardDominate (power discardedPower : Int) (nextTurn : Bool)
    (expected : Bool) : Option Bool := do
  let (defending, history) ← attackFollowingDiscard power discardedPower 2
  let current := if nextTurn then { defending with turn := defending.turn + 1 } else defending
  let qualified := hasQualifyingDiscard current.turn payer history
  let begun := if qualified then grantActiveAttack current .dominate else current
  let link ← begun.combat.bind CombatChain.activeLink?
  let (equipped, armor) ← placeCard begun opponent .head armorDefender
  let (withOne, first) ← placeInHand equipped opponent ordinaryDefender
  let (ready, second) ← placeInHand withOne opponent ordinaryDefender
  let block (id : ObjId) : Action := ⟨.player opponent, .defendCard id⟩
  let firstAndArmor ← runActions ready [block first, block armor]
  let afterBlock ← firstAndArmor.combat.bind CombatChain.activeLink?
  return history.length == 1 && linkAttackPower begun link == power.toNat &&
    linkHasKeyword begun link .dominate == expected && afterBlock.defending.length == 2 &&
    (legalActions firstAndArmor).contains (block second) == !expected &&
    (runActions firstAndArmor [block second]).isSome == !expected

#guard ([6, 5, 4] : List Int).all fun power =>
  discardDominate power 6 false true == some true &&
  discardDominate power 5 false false == some true &&
  discardDominate power 6 true false == some true

-- CRU016–018 motivate a discard-gated modifier to power rather than base power (CR 6.3.2h).
private def discardPower (power discardedPower : Int) (nextTurn : Bool) (bonus : Nat) :
    Option Bool := do
  let (defending, history) ← attackFollowingDiscard power discardedPower 3
  let current := if nextTurn then { defending with turn := defending.turn + 1 } else defending
  let link ← current.combat.bind CombatChain.activeLink?
  let id ← link.attack
  let effect : ContinuousEffect :=
    { id := current.nextTimestamp, source := id, controller := payer, target := .obj id
      op := .addPower 1, duration := .thisChainLink, timestamp := ⟨current.nextTimestamp⟩ }
  let ready := if hasQualifyingDiscard current.turn payer history then
    { current with activeEffects := current.activeEffects ++ [effect]
                   nextTimestamp := current.nextTimestamp + 1 }
  else current
  let derived ← ready.characteristics id
  let resolved ← runActions ready (⟨.player opponent, .defendDone⟩ ::
    (passBoth ++ passBoth ++ passBoth))
  return derived.basePower == some power && linkAttackPower ready link == power.toNat + bonus &&
    (ready.poolOf payer).resources == 0 &&
    ready.lifeOf opponent - resolved.lifeOf opponent == power + Int.ofNat bonus

#guard ([7, 6, 5] : List Int).all fun power =>
  discardPower power 6 false 1 == some true &&
  discardPower power 5 false 0 == some true &&
  discardPower power 6 true 0 == some true

-- CRU019–021 motivate testing an attack's Go Again after both random payment outcomes
-- (CR 5.1.9, 7.6, 8.3.5).
private def discardCostWithGoAgain (power : Int) : Option Bool := do
  let attacker := discardAttack power 1 [.goAgain]
  let state : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[attacker, payment, ordinaryDefender]⟩, turn := 2
      turnOrder := [payer, opponent], active := some payer, phase := .actionPhase
      pending := [.priority payer 0] }
  let ready := ((state.setLife payer 20).setLife opponent 20).setPool payer
    { actionPoints := 1, resources := 1 }
  let (withAttack, attackerId) ← placeInHand ready payer attacker
  let (withDiscard, first) ← placeInHand withAttack payer payment
  let (withReserve, second) ← placeInHand withDiscard payer ordinaryDefender
  let picking ← runActions withReserve [⟨.player payer, .playCard attackerId⟩]
  let paidWith (discarded kept : ObjId) (expected : CardId) : Option Bool := do
    let paid ← runActions picking [⟨.chance, .shuffleOrder [discarded, kept]⟩]
    let defending ← runActions paid (passBoth ++ passBoth)
    let finished ← runActions defending (⟨.player opponent, .defendDone⟩ ::
      (passBoth ++ passBoth ++ passBoth))
    let graveyard := Zone.player payer .graveyard
    let discardedCards := (paid.zone graveyard).filterMap (fun id =>
      (paid.cardDefOf? id).map (·.id))
    return paid.zone (.player payer .hand) == [kept] && discardedCards == [expected] &&
      (paid.poolOf payer).resources == 0 && (paid.poolOf payer).actionPoints == 0 &&
      (finished.poolOf payer).actionPoints == 1 && 20 - finished.lifeOf opponent == power
  let paidFirst ← paidWith first second payment.id
  let paidSecond ← paidWith second first ordinaryDefender.id
  return picking.pending.head? == some (.chanceShuffle (.player payer .hand)) &&
    paidFirst && paidSecond

#guard ([4, 3, 2] : List Int).all fun power => discardCostWithGoAgain power == some true

end FabTest.CruRuleSimulations
