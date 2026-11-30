module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Crucible of War Ninja combat chain simulations -/

namespace FabTest.CruNinjaChainSimulations

open Fab FabTest.CruSimulationFixtures

private def priorLink (ordinal : Nat) (name : String) (hit : Bool) : ChainLink :=
  { linkId := ⟨ordinal⟩, attacker := payer, defender := opponent, hit
    attackLki := { cardId := none, name, owner := payer, controller := payer } }

private def chainFixture (cards : List CardDef) (history : List ChainLink) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0]
      combat := some { step := .resolution, links := history } }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer
    { actionPoints := 1, resources := 2 }

private def strike (id : String) (power : Int) (keywords : List KeywordInst := [.combo]) :
    CardDef :=
  { id := ⟨id⟩
    front := { name := "Test strike", types := [.action], subtypes := [.attack]
               cost := some { actionPoints := 1 }, power := some power, keywords } }

private def beginLink (state : GameState) (card : CardDef) : Option (GameState × ChainLink) := do
  let (ready, id) ← placeInHand state payer card
  let defending ← runActions ready (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  return (defending, link)

private def matchesPreceding (state : GameState) (link : ChainLink) (names : List String) : Bool :=
  link.attack.any fun id =>
    names.any fun name => evalCondition state link.attacker id false (.prevChainLinkNamed name)

private def boostLink (state : GameState) (link : ChainLink) (power : Int) (goAgain : Bool) :
    GameState :=
  match link.attack with
  | none => state
  | some attack =>
    let boosted := applyChainLinkMod state payer attack [] (.obj .currentAttack)
      (.addPower (.const power)) .thisChainLink
    if goAgain then
      applyChainLinkMod boosted payer attack [] (.obj .currentAttack) (.grantKeyword .goAgain)
        .thisChainLink
    else boosted

-- CRU055 uses either of two immediately preceding attacks, and checks a revealed
-- card's Combo label before moving the card or granting the bonuses (CR 2.7, 8.3.6).
private def revealComboTop (state : GameState) (link : ChainLink) (names : List String) :
    GameState × List Event :=
  if !matchesPreceding state link names then (state, []) else
    let deck := Zone.player payer .deck
    let hand := Zone.player payer .hand
    match (state.zone deck).head? with
    | none => (state, [])
    | some top =>
      match state.cardDefOf? top with
      | none => (state, [])
      | some card =>
        let reveal := Event.revealed payer top card.id
        if !card.front.keywords.contains .combo then (state, [reveal]) else
          match moveObj state top hand .top false with
          | none => (state, [reveal])
          | some (moved, current) =>
            (boostLink moved link 3 true, [reveal, .moved top current deck hand])

private def revealComboScenario (preceding : String) (hasCard hasCombo : Bool) : Option Bool := do
  let attack := strike "simulation-combo-reveal-attack" 1
  let revealed := strike "simulation-combo-revealed-card" 3 (if hasCombo then [.combo] else [])
  let base := chainFixture [attack, revealed] [priorLink 1 preceding false]
  let prepared ← if hasCard then (placeCard base payer .deck revealed).map Prod.fst else some base
  let (started, link) ← beginLink prepared attack
  let sources := ["Test preceding chain attack", "Test repeated chain attack"]
  let (resolved, events) := revealComboTop started link sources
  let modified ← resolved.combat.bind CombatChain.activeLink?
  let qualifies := sources.contains preceding && hasCard
  let bonus := qualifies && hasCombo
  return events.length == (if bonus then 2 else if qualifies then 1 else 0) &&
    (resolved.zone (.player payer .hand)).length == (if bonus then 1 else 0) &&
    (resolved.zone (.player payer .deck)).length == (if hasCard && !bonus then 1 else 0) &&
    linkAttackPower resolved modified == (if bonus then 4 else 1) &&
    linkHasKeyword resolved modified .goAgain == bonus

#guard revealComboScenario "Test preceding chain attack" true true == some true
#guard revealComboScenario "Test repeated chain attack" true true == some true
#guard revealComboScenario "Test preceding chain attack" true false == some true
#guard revealComboScenario "Test unrelated chain attack" true true == some true
#guard revealComboScenario "Test repeated chain attack" false true == some true

private def defenseCard (name : String) (type : CardType) (basePower : Option Int := none) :
    CardDef :=
  { id := ⟨name⟩
    front := { name, types := [type], defense := some 2, power := basePower
               subtypes := if basePower.isSome then [.attack] else [] } }

-- CRU056 distinguishes the two chosen action-card defense categories and also
-- rules out playing a defense reaction to the restricted link (CR 7.3.2, 7.4, 8.3.6).
private def restrictDefenseOfChosenType (state : GameState) (attackCards : Bool)
    (id : ObjId) : Bool :=
  (state.characteristics id).any fun chars =>
    chars.types.contains .action && chars.subtypes.contains .attack == attackCards

private def chosenDefenseScenario (qualified attackCards : Bool) : Option Bool := do
  let expected := "Test preceding defense-choice opener"
  let earlier := priorLink 1 (if qualified then expected else "Test unrelated opener") false
  let strike := strike "simulation-combo-defense-choice" 3
  let attack := defenseCard "Test attacking defender" .action (some 3)
  let normal := defenseCard "Test non-attacking defender" .action
  let reaction := defenseCard "Test defense reaction" .defenseReaction
  let equipment := defenseCard "Test armor" .equipment
  let instant := defenseCard "Test instant" .instant
  let initial := chainFixture [strike, attack, normal, reaction, equipment, instant] [earlier]
  let (withAttack, attacking) ← placeInHand initial opponent attack
  let (withNormal, action) ← placeInHand withAttack opponent normal
  let (withInstant, instantId) ← placeInHand withNormal opponent instant
  let (withArmor, armor) ← placeCard withInstant opponent .head equipment
  let (ready, response) ← placeInHand withArmor opponent reaction
  let (defending, link) ← beginLink ready strike
  let restricting := matchesPreceding defending link [expected]
  let boosted := if restricting then boostLink defending link 2 false else defending
  let current ← boosted.combat.bind CombatChain.activeLink?
  let allowed (id : ObjId) := canDefendWith boosted current opponent id &&
    (!restricting || restrictDefenseOfChosenType boosted attackCards id)
  let reacting ← runActions boosted
    (⟨.player opponent, .defendDone⟩ :: (passBoth ++ [⟨.player payer, .pass⟩]))
  let responseAction : Action := ⟨.player opponent, .playCard response⟩
  let normallyAllowed := (legalActions reacting).contains responseAction
  let allowedReaction := normallyAllowed &&
    (!restricting || restrictDefenseOfChosenType reacting attackCards response)
  return restricting == qualified && linkAttackPower boosted current == (if qualified then 5 else 3) &&
    allowed attacking == (!qualified || attackCards) &&
    allowed action == (!qualified || !attackCards) && allowed armor == !qualified &&
    allowed instantId == !qualified && normallyAllowed && allowedReaction == !qualified

#guard chosenDefenseScenario true true == some true
#guard chosenDefenseScenario true false == some true
#guard chosenDefenseScenario false true == some true

-- CRU057–CRU059 compare an attack action defender's base power to link
-- count while granting the attacker power and Go Again (CR 6.3.2g, 7.3.2, 8.3.6).
private def basePowerDefenseScenario (power : Int) (qualified : Bool) : Option Bool := do
  let expected := "Test prior base-power opener"
  let strike := strike "simulation-link-base-power-strike" power
  let boundary := defenseCard "Test defending power two" .action (some 2)
  let excess := defenseCard "Test defending power three" .action (some 3)
  let plain := defenseCard "Test defending action without attack" .action
  let earlier := priorLink 1 (if qualified then expected else "Test unrelated opener") false
  let start := chainFixture [strike, boundary, excess, plain] [earlier]
  let (withBoundary, boundaryId) ← placeInHand start opponent boundary
  let (withExcess, excessId) ← placeInHand withBoundary opponent excess
  let (ready, plainId) ← placeInHand withExcess opponent plain
  let (defending, link) ← beginLink ready strike
  let restrictions := matchesPreceding defending link [expected]
  let effect (id : Nat) (target : ObjId) (op : EffectOp) : ContinuousEffect :=
    { id, source := target, controller := opponent, target := .obj target, op, timestamp := ⟨id⟩ }
  let boosted := if restrictions then boostLink defending link 1 true else defending
  let altered := { boosted with
    activeEffects := [effect 1 boundaryId (.addPower 3), effect 2 excessId (.subPower 2)] }
  let current ← altered.combat.bind CombatChain.activeLink?
  let allowed (state : GameState) (id : ObjId) :=
    canDefendWith state current opponent id &&
      (!restrictions || !(state.characteristics id).any (fun chars =>
        chars.types.contains .action && chars.subtypes.contains .attack &&
          chars.basePower.any (fun n => Int.ofNat current.linkId.n < n)))
  let reset := { altered with
    activeEffects := altered.activeEffects ++ [effect 3 excessId (.setBasePower 2)] }
  return restrictions == qualified && current.linkId.n == 2 &&
    linkAttackPower altered current == (power + if qualified then 1 else 0).toNat &&
    linkHasKeyword altered current .goAgain == qualified &&
    allowed altered boundaryId && allowed altered excessId == !qualified &&
    allowed altered plainId && allowed reset excessId

#guard basePowerDefenseScenario 3 true == some true
#guard basePowerDefenseScenario 2 true == some true
#guard basePowerDefenseScenario 1 true == some true
#guard basePowerDefenseScenario 3 false == some true

-- CRU060–CRU062 count all hits on the chain, including the current hit, and
-- require a single ordered return after drawing (CR 3.7, 6.7, 7.5, 8.3.6).
private def chainHits (state : GameState) (player : PlayerId) : Nat :=
  ((state.combat.map (·.links)).getD []).countP fun link => link.attacker == player && link.hit

private def returnDrawnCards (state : GameState) (count : Nat) (order : List ObjId) :
    Option GameState := do
  let hand := state.zone (.player payer .hand)
  if order.length != min count hand.length || order.eraseDups != order ||
      !order.all (hand.contains ·) then none
  else
    order.reverse.foldlM (fun board id =>
      (moveObj board id (.player payer .deck) .top false).map Prod.fst) state

private def drawReturnScenario (power : Int) (qualified hits : Bool) : Option Bool := do
  let expected := "Test preceding draw-return opener"
  let shallBoost := if qualified then expected else "Test unrelated attack"
  let attack := strike "simulation-chain-hit-draw-attack" power
  let held := defenseCard "Test card held before drawing" .action
  let top := defenseCard "Test original top of deck" .action
  let second := defenseCard "Test original second card" .action
  let bottom := defenseCard "Test original third card" .action
  let deck := Zone.player payer .deck
  let hand := Zone.player payer .hand
  let initial := chainFixture [attack, held, top, second, bottom]
    [priorLink 2 shallBoost false, priorLink 1 "Test earlier hit" true]
  let (heldState, alreadyHeld) ← placeInHand initial payer held
  let (withBottom, bottomId) ← placeCard heldState payer .deck bottom
  let (withSecond, _) ← placeCard withBottom payer .deck second
  let (ready, _) ← placeCard withSecond payer .deck top
  let (defending, link) ← beginLink ready attack
  let combo := matchesPreceding defending link [expected]
  let boosted := if combo then boostLink defending link 1 true else defending
  let current ← boosted.combat.bind CombatChain.activeLink?
  let id ← current.attack
  let completed := finishCombatDamage boosted id (if hits then 1 else 0) []
  let last ← completed.combat.bind CombatChain.activeLink?
  let total := chainHits completed payer
  let matchesRule := combo == qualified && linkHasKeyword boosted current .goAgain == qualified &&
    linkAttackPower boosted current == (power + (if qualified then 1 else 0)).toNat &&
    total == (if hits then 2 else 1)
  let drawCount := if combo && last.hit then total else 0
  let (drawn, _) ←
    (advance 64 { completed with pending := [.draw payer drawCount, .priority payer 0] } []).toOption
  if !qualified || !hits then
    return matchesRule && drawCount == 0 && drawn.zone deck == completed.zone deck &&
      drawn.zone hand == [alreadyHeld]
  else
    let newest ← (drawn.zone hand).head?
    let older ← (drawn.zone hand)[1]?
    let returned ← returnDrawnCards drawn drawCount [alreadyHeld, newest]
    let sameDeckIds := (returned.zone deck).map (fun id => (returned.cardDefOf? id).map (·.id))
    return matchesRule && drawn.zone deck == [bottomId] &&
      (drawn.cardDefOf? newest).any (·.id == second.id) &&
      (drawn.cardDefOf? older).any (·.id == top.id) &&
      (returnDrawnCards drawn drawCount [alreadyHeld]).isNone &&
      (returnDrawnCards drawn drawCount [alreadyHeld, alreadyHeld]).isNone &&
      (returnDrawnCards drawn drawCount [alreadyHeld, bottomId]).isNone &&
      returned.zone hand == [older] && sameDeckIds == [some held.id, some second.id, some bottom.id]

#guard drawReturnScenario 3 true true == some true
#guard drawReturnScenario 2 true true == some true
#guard drawReturnScenario 1 true true == some true
#guard drawReturnScenario 3 false true == some true
#guard drawReturnScenario 3 true false == some true

-- CRU064–CRU065 use the current chain link ordinal, even when every prior
-- attack missed (CR 3.5.4, 7.2, 7.7).
private def laterLinkBonusScenario (power : Int) (preceding : Nat) : Option Bool := do
  let base := strike "simulation-later-link-bonus" power []
  let addBonus := Effect.ifThen (.chainLinkAtLeast 3)
    (.grant .self_ (.addPower (.const 2)) .thisChainLink) .nop
  let attack := { base with front := { base.front with
    cost := some { actionPoints := 1, resources := 2 }
    playEffect := some { body := addBonus } } }
  let history := ((List.range preceding).map fun i => priorLink (i + 1) "Test prior miss" false).reverse
  let initial := chainFixture [attack] history
  let (defending, link) ← beginLink initial attack
  let closed := (closeCombatChainStep initial).1
  let (fresh, first) ← beginLink closed attack
  let bonus := if preceding >= 2 then 2 else 0
  return link.linkId.n == preceding + 1 && linkAttackPower defending link == (power + bonus).toNat &&
    (defending.poolOf payer).resources == 0 &&
    first.linkId.n == 1 && linkAttackPower fresh first == power.toNat

#guard laterLinkBonusScenario 4 0 == some true
#guard laterLinkBonusScenario 4 1 == some true
#guard laterLinkBonusScenario 4 2 == some true
#guard laterLinkBonusScenario 3 2 == some true
#guard laterLinkBonusScenario 3 4 == some true

-- CRU066–CRU068 and CRU070–CRU071 grant Go Again to the current link only
-- after positive damage remains after prevention (CR 6.6, 7.5, 7.6.2).
private def goAgainOnHitScenario (power cost prevention : Nat) : Option Bool := do
  let fixture := strike "simulation-hit-returns-action-point" power []
  let attack := { fixture with front := { fixture.front with
    cost := some { actionPoints := 1, resources := cost }
    abilities := [.triggered .onHit false none none
      { body := .grant .self_ (.grantKeyword .goAgain) .thisChainLink }] } }
  let board := chainFixture [attack] []
  let shielded := (execPrim board opponent ⟨0⟩ []
    (.preventDamageOnce .controller (.const prevention))).1
  let (defending, _) ← beginLink shielded attack
  let finish := ⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth)
  let damaged ← runActions defending finish
  let before ← damaged.combat.bind CombatChain.activeLink?
  let expectedDamage := power - prevention
  let checked := !linkHasKeyword damaged before .goAgain &&
    before.damageDealt == expectedDamage && damaged.lifeOf opponent == 40 - Int.ofNat expectedDamage &&
    (damaged.poolOf payer).resources == 2 - cost
  if expectedDamage == 0 then
    let finished ← runActions damaged passBoth
    return checked && damaged.pendingTriggers.isEmpty && (finished.poolOf payer).actionPoints == 0
  else
    let [trigger] ← some damaged.pendingTriggers | none
    let ordered ← runActions damaged ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
    let finished ← runActions ordered passBoth
    let after ← finished.combat.bind CombatChain.activeLink?
    let (_, next) ← beginLink finished attack
    return checked && some trigger.source == before.attack &&
      linkHasKeyword finished after .goAgain && (finished.poolOf payer).actionPoints == 1 &&
      !next.grantedKeywords.contains .goAgain

#guard goAgainOnHitScenario 4 0 3 == some true
#guard goAgainOnHitScenario 3 0 0 == some true
#guard goAgainOnHitScenario 2 0 0 == some true
#guard goAgainOnHitScenario 4 1 0 == some true
#guard goAgainOnHitScenario 3 1 0 == some true
#guard goAgainOnHitScenario 4 0 4 == some true
#guard goAgainOnHitScenario 3 1 3 == some true

end FabTest.CruNinjaChainSimulations
