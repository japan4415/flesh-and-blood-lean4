module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Crucible of War Runeblade rule simulations -/

namespace FabTest.CruRunebladeSimulations

open Fab FabTest.CruSimulationFixtures

private def runeblade : Supertype := .class_ .runeblade

private def chant : CardDef :=
  let body := Effect.seqL [.prim (.destroy .self_),
    .prim (.dealDamage .arcane .opposingHero (.const 1))]
  { id := ⟨"simulation-arcane-aura-token"⟩
    front := { name := "Test arcane token", types := [.token], subtypes := [.aura]
               abilities := [.triggered .onPlayAttackOrWeapon false none none { body }] } }

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨chant :: cards⟩, turn := 3, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 4 }

private def chantCount (state : GameState) (player : PlayerId := payer) : Nat :=
  controlledPermanentCount state player chant.id

private def mint (state : GameState) (count : Nat) : GameState :=
  (execPrim state payer ⟨0⟩ [] (.createToken .controller chant.id count)).1

private def dealtArcane (state : GameState) : Bool :=
  state.arcaneDamageThisTurn.any fun event =>
    event.controller == payer && event.target == opponent && event.amount > 0

private def resolveOne (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def attackFixture (name : String) (power : Int) (cost : Nat) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack]
               supertypes := [runeblade], power := some power
               cost := some { actionPoints := 1, resources := cost } } }

private def announceAttack (state : GameState) (id : ObjId) : Option GameState :=
  runActions state (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))

private def finishDamage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

-- CRU140 prevents life gain only for the unique leader while the weapon
-- is installed, evaluating current life separately for each event (CR 2.5, 8.5.7).
private def gainUnderBlade (state : GameState) (source : ObjId) (player : PlayerId)
    (amount : Nat) : GameState :=
  let installed := (state.locate source).any (·.isArena)
  let uniqueLeader := (allPlayers state.playerCount).all fun p =>
    p == player || state.lifeOf p < state.lifeOf player
  if installed && uniqueLeader then state else
    (execPrim state payer source [] (.gainLife (.seated player) (.const amount))).1

private def healingSwordScenario : Option Bool := do
  let sword : CardDef :=
    { id := ⟨"simulation-leader-life-sword"⟩
      front := { name := "Test sword", types := [.weapon], subtypes := [.sword, .twoHanded]
                 power := some 3, abilities := [.activated .action true
                   { actionPoints := 1, resources := 1 } [] none false
                   { body := .prim .weaponAttack }] } }
  let initial := (board [sword]).setLife opponent 29
  let (ready, swordId) ← placeCard initial payer .weapon sword
  let blocked := gainUnderBlade ready swordId payer 2
  let caughtUp := gainUnderBlade ready swordId opponent 1
  let overtaken := gainUnderBlade caughtUp swordId opponent 2
  let leaderBlocked := gainUnderBlade overtaken swordId opponent 1
  let attacked ← runActions leaderBlocked
    (⟨.player payer, .attackWeapon swordId⟩ :: (passBoth ++ passBoth))
  let damaged ← finishDamage attacked
  let link ← damaged.combat.bind CombatChain.activeLink?
  let following := gainUnderBlade damaged swordId payer 1
  let destroyed := (destroyManyObjs following [swordId]).1
  let enabled := gainUnderBlade destroyed swordId payer 1
  return blocked.lifeOf payer == 30 && caughtUp.lifeOf opponent == 30 &&
    overtaken.lifeOf opponent == 32 && leaderBlocked.lifeOf opponent == 32 &&
    link.damageDealt == 3 && (damaged.poolOf payer).resources == 3 &&
    following.lifeOf payer == 30 && enabled.lifeOf payer == 31

#guard healingSwordScenario == some true

-- CRU141 reserves separate attack and non-attack discounts, each using the
-- Runechants controlled at that announcement (CR 5.1.7, 5.2, 8.3.10).
private structure RunechantDiscount where
  turn : Nat
  attackAvailable : Bool := true
  nonAttackAvailable : Bool := true

private def payWithRunechantDiscount (state : GameState) (card : CardDef)
    (discount : RunechantDiscount) : Option (GameState × RunechantDiscount) := do
  let attacks := card.front.hasSubtype .attack
  let available := if attacks then discount.attackAvailable else discount.nonAttackAvailable
  let uses := state.turn == discount.turn && card.front.hasType .action && available
  let cost := cardPlayCost card
  let paid ← spendAssetCost state payer
    { cost with resources := cost.resources - (if uses then chantCount state else 0) }
  let rest := if !uses then discount else if attacks then { discount with attackAvailable := false }
    else { discount with nonAttackAvailable := false }
  return (paid, rest)

private def twoRunechantDiscounts (attackFirst : Bool) : Option Bool := do
  let armor : CardDef :=
    { id := ⟨"simulation-runic-discount-armor"⟩
      front := { name := "Test discount armor", types := [.equipment], subtypes := [.chest]
                 defense := some 2, keywords := [.temper]
                 abilities := [.activated .instant false {} [{ cost := .destroySelf }]
                   none false { body := .nop }] } }
  let attack := attackFixture "Test discounted attack" 4 3
  let nonAttack : CardDef :=
    { id := ⟨"simulation-discount-nonattack"⟩
      front := { name := "Test non-attack", types := [.action]
                 cost := some { actionPoints := 1, resources := 3 } } }
  let (installed, source) ← placeCard (board [armor, attack, nonAttack]) payer .chest armor
  let (onChain, defender) ← moveObj installed source .combatChain .top false
  let worn := (applyEquipmentWear onChain defender).1
  let (onChainAgain, weakened) ← moveObj worn defender .combatChain .top false
  let broken := (applyEquipmentWear onChainAgain weakened).1
  let paid ← runActions (mint installed 1) [⟨.player payer, .activateAbility source 0 none⟩]
  let prepared ← runActions paid passBoth
  let flags : RunechantDiscount := ⟨prepared.turn, true, true⟩
  let firstCard := if attackFirst then attack else nonAttack
  let secondCard := if attackFirst then nonAttack else attack
  let firstReady := (mint prepared 1).setPool payer { actionPoints := 2, resources := 1 }
  let (first, next) ← payWithRunechantDiscount firstReady firstCard flags
  let less := (destroyManyObjs first ((first.zone (.player payer .permanent)).take 1)).1
  let secondReady := less.setPool payer { actionPoints := 1, resources := 2 }
  let (second, consumed) ← payWithRunechantDiscount secondReady secondCard next
  let expired := { firstReady with turn := firstReady.turn + 1 }
  return objEffectiveDefense worn defender == some 1 &&
    (broken.zone (.player payer .chest)).isEmpty &&
    (prepared.zone (.player payer .chest)).isEmpty &&
    (prepared.poolOf payer) == (installed.poolOf payer) &&
    chantCount prepared == 1 && chantCount firstReady == 2 && chantCount second == 1 &&
    (first.poolOf payer).resources == 0 && (second.poolOf payer).resources == 0 &&
    (payWithRunechantDiscount firstReady firstCard next).isNone &&
    (payWithRunechantDiscount expired firstCard flags).isNone &&
    !consumed.attackAvailable && !consumed.nonAttackAvailable

#guard twoRunechantDiscounts true == some true
#guard twoRunechantDiscounts false == some true

-- CRU142 creates separate sets of Runechants for each true condition at
-- attack and on hit. Arcane damage during attack payment can enable a clause (CR 6.6, 7.2, 7.5).
private def threeCreationWindows (nonAttack hasChant hits increase : Bool) : Option Bool := do
  let base := attackFixture "Test runic attack" 4 3
  let attack := { base with front := { base.front with
    abilities := [.triggered .onHit false none none { body := .prim (.createToken .controller chant.id 1) }] } }
  let setup : CardDef :=
    { id := ⟨"simulation-nonattack-action-history"⟩
      front := { name := "Test non-attack action", types := [.action], keywords := [.goAgain]
                 cost := some { actionPoints := 1 } } }
  let (withAttack, attackId) ← placeInHand (board [attack, setup]) payer attack
  let (ready, setupId) ← placeInHand withAttack payer setup
  let opened ← if nonAttack then runActions ready (⟨.player payer, .playCard setupId⟩ :: passBoth)
    else some ready
  let existing := if hasChant then mint opened 1 else opened
  let prepared := if increase then applyChainLinkMod existing payer setupId [] (.player .controller)
    (.addTokenCreation chant.id 1) .thisTurn else existing
  let announced ← runActions prepared [⟨.player payer, .playCard attackId⟩]
  let afterPrior ← if hasChant then resolveOne announced else some announced
  let defending ← runActions afterPrior (passBoth ++ passBoth)
  let afterNonAttack := if defending.nonAttackActionsThisTurn.contains payer then mint defending 1
    else defending
  let start := if dealtArcane defending then mint afterNonAttack 1 else afterNonAttack
  let shielded := if hits then start else
    (execPrim start opponent attackId [] (.preventDamageOnce .controller (.const 4))).1
  let damaged ← finishDamage shielded
  let final ← if hits then resolveOne damaged else some damaged
  let scale := if increase then 2 else 1
  let expected := (if nonAttack then 1 else 0) + (if hasChant then 1 else 0)
  return dealtArcane defending == hasChant && chantCount defending == 0 &&
    chantCount start == expected * scale &&
    chantCount final == (expected + if hits then 1 else 0) * scale &&
    (damaged.poolOf payer).resources == 1 &&
    final.lifeOf opponent == 30 - (if hasChant then 1 else 0) - (if hits then 4 else 0)

#guard threeCreationWindows true true true true == some true
#guard threeCreationWindows false true false false == some true
#guard threeCreationWindows true false true false == some true
#guard threeCreationWindows false false true false == some true

-- CRU143's arcane-damage timing permission is independent from choosing
-- and playing the targeted attack from the graveyard (CR 3.3, 5.1, 8.5.3).
private def banishRunebladeAttack (state : GameState) (source target : ObjId) :
    Option (GameState × ObjId) := do
  let graveyard := Zone.player payer .graveyard
  let eligible := (state.zone graveyard).contains target && (state.objectFace? target).any
    (cardFaceMatches { CardFilter.attackAction with supertypes := [runeblade] })
  if !eligible then none else
    let (moved, id) ← moveObj state target (.player payer .banished)
    let permission : ContinuousEffect :=
      { id := moved.nextTimestamp, source, controller := payer, target := .obj id
        op := .allowBanishedPlay none, timestamp := ⟨moved.nextTimestamp⟩, duration := .thisTurn }
    return ({ moved with
      activeEffects := moved.activeEffects ++ [permission], nextTimestamp := moved.nextTimestamp + 1 }, id)

private def banishAndPlayScenario (asInstant : Bool) : Option Bool := do
  let spell : CardDef :=
    { id := ⟨"simulation-play-graveyard-attack"⟩
      front := { name := "Test graveyard spell", types := [.action], supertypes := [runeblade]
                 cost := some { actionPoints := 1, resources := 2 }, keywords := [.goAgain] } }
  let attack := attackFixture "Test target attack" 4 1
  let base := attackFixture "Test other class attack" 4 1
  let wrong := { base with front := { base.front with supertypes := [.generic] } }
  let start := board [spell, attack, wrong]
  let (withSpell, spellId) ← placeInHand start payer spell
  let (withTarget, target) ← placeCard withSpell payer .graveyard attack
  let (withWrong, wrongClass) ← placeCard withTarget payer .graveyard wrong
  let (ready, otherOwner) ← placeCard withWrong opponent .graveyard attack
  let response := { ready.setPool payer { resources := 4 } with active := some opponent }
  let dealt := (applyDamageWithPrevention response opponent .arcane 1 (some (payer, spellId))).1
  let allowed := if dealtArcane dealt then applyChainLinkMod dealt payer spellId []
    (.player .controller) (.nextCardAsInstant { nameIn := [spell.front.name] } 0) .thisTurn else dealt
  let current := if asInstant then allowed else ready
  let resolved ← runActions current (⟨.player payer, .playCard spellId asInstant⟩ :: passBoth)
  let (banished, id) ← banishRunebladeAttack resolved spellId target
  let expired := banished.expireEffects .thisTurn
  let expectedPoints := if asInstant then 0 else 1
  let checked := !canPlayCard response payer spellId true && !canPlayCard dealt payer spellId true &&
    canPlayCard allowed payer spellId true && !canPlayCard allowed payer spellId &&
    (banishRunebladeAttack resolved spellId wrongClass).isNone &&
    (banishRunebladeAttack resolved spellId otherOwner).isNone &&
    (resolved.poolOf payer).actionPoints == expectedPoints && (resolved.poolOf payer).resources == 2 &&
    canPlayFromBanished banished payer id && !canPlayFromBanished expired payer id &&
    !canPlayFromBanished banished payer id true && expired.zone (.player payer .banished) == [id]
  if asInstant then return checked
  else
    let attacking ← announceAttack banished id
    let link ← attacking.combat.bind CombatChain.activeLink?
    return checked && linkAttackPower attacking link == 4 &&
      (attacking.poolOf payer).resources == 1 && (attacking.zone (.player payer .banished)).isEmpty

#guard banishAndPlayScenario true == some true
#guard banishAndPlayScenario false == some true

-- CRU144 changes a chosen damage-prevention event only while the aura is
-- installed, destroying no more of the controller's tokens than it prevents
-- (CR 4.3, 6.4, 8.5.3).
private def tokenPreventionDamage (state : GameState) (aura : ObjId) (player : PlayerId)
    (kind : DamageKind) (amount : Nat) (applyFirst : Bool := false) : GameState :=
  let tokens := (state.zone (.player payer .permanent)).filter fun id =>
    (state.cardDefOf? id).any (·.id == chant.id) &&
      (state.characteristics id).any (·.controller == payer)
  if player != payer || !(state.zone (.player payer .permanent)).contains aura || tokens.isEmpty then
    (applyDamageWithPrevention state player kind amount).1
  else
    let effect := state.nextTimestamp
    let prepared := (execPrim state payer aura []
      (.preventNextDamage .controller (.const tokens.length) .thisTurn)).1
    let order := if applyFirst then [effect] else []
    let result := applyReplacementPipeline order (activeDamageReplacements prepared player)
      { event := .damage player kind amount }
    let spent := tokens.length - (result.shieldRemainders.lookup effect).getD tokens.length
    let settled := (settleDamage prepared player kind result).1
    let unshielded := { settled with
      activeReplacements := settled.activeReplacements.filter (·.id != effect) }
    (destroyManyObjs unshielded (tokens.take spent)).1

private def runeBarrierScenario : Option Bool := do
  let aura : CardDef :=
    { id := ⟨"simulation-token-damage-barrier"⟩
      front := { name := "Test token barrier", types := [.action], subtypes := [.aura]
                 cost := some { actionPoints := 1, resources := 3 }, abilities := [
                   .triggered .onEnterArena false none none
                     { body := .prim (.createToken .controller chant.id 4) },
                   .triggered .onStartOfActionPhase false none none
                     { body := .prim (.destroy .self_) }] } }
  let (ready, auraId) ← placeInHand (board [aura]) payer aura
  let coming ← runActions ready (⟨.player payer, .playCard auraId⟩ :: passBoth)
  let arena := Zone.player payer .permanent
  let permanent ← (coming.zone arena).head?
  let installed ← resolveOne coming
  let enemies := (execPrim installed opponent permanent [] (.createToken .controller chant.id 2)).1
  let other := tokenPreventionDamage enemies permanent opponent .arcane 1
  let prevented := tokenPreventionDamage other permanent payer .physical 2
  let part := tokenPreventionDamage prevented permanent payer .arcane 3
  let noTokens := tokenPreventionDamage part permanent payer .generic 1
  let another := (execPrim enemies payer permanent [] (.preventDamageOnce .controller (.const 1))).1
  let ordinaryFirst := tokenPreventionDamage another permanent payer .physical 1
  let tokenFirst := tokenPreventionDamage another permanent payer .physical 1 true
  let phase (state : GameState) (p : PlayerId) (turn : Nat) : Option GameState :=
    let staged := { state with turn, active := some p, pending := [.actionPhaseStart p] }
    ((advance 64 staged []).toOption).map Prod.fst
  let otherTurn ← phase enemies opponent 4
  let ownerTurn ← phase otherTurn payer 5
  let expired ← resolveOne ownerTurn
  let exposed := tokenPreventionDamage expired permanent payer .physical 1
  return chantCount installed == 4 && chantCount other opponent == 2 &&
    other.lifeOf opponent == 29 && chantCount prevented == 2 && prevented.lifeOf payer == 30 &&
    chantCount part == 0 && chantCount part opponent == 2 && part.lifeOf payer == 29 &&
    noTokens.lifeOf payer == 28 && (noTokens.zone arena).contains permanent &&
    chantCount ordinaryFirst == 4 && chantCount tokenFirst == 3 &&
    otherTurn.pendingTriggers.isEmpty && !(expired.zone arena).contains permanent &&
    chantCount expired == 4 && exposed.lifeOf payer == 29

#guard runeBarrierScenario == some true

private def runebladeAttack : CardFilter :=
  { CardFilter.attackAction with supertypes := [runeblade] }

-- CRU145–CRU147 attach both effects to the same next Runeblade attack
-- action, with the token effect requiring a hit (CR 6.2, 6.6, 7.5, 7.6.2).
private def nextRunebladeScenario (tokens : Nat) (hits : Bool) : Option Bool := do
  let modifier := Effect.seqL
    [.grant (.nextAttack runebladeAttack) (.grantKeyword .goAgain) .thisTurn,
     .grant (.nextAttack runebladeAttack)
       (.grantTrigger .onHit none (.prim (.createToken .controller chant.id tokens))) .thisTurn]
  let setup : CardDef :=
    { id := ⟨"simulation-next-runeblade-setup"⟩
      front := { name := "Test Runeblade setup", types := [.action], keywords := [.goAgain]
                 cost := some { actionPoints := 1 }, playEffect := some { body := modifier } } }
  let attack := attackFixture "Test Runeblade attack" 3 0
  let base := attackFixture "Test foreign-class attack" 3 0
  let next := { base with front := { base.front with supertypes := [.generic], keywords := [.goAgain] } }
  let (hand, setupId) ← placeInHand (board [setup, attack, next]) payer setup
  let (withNext, nextId) ← placeInHand hand payer next
  let (ready, attackId) ← placeInHand withNext payer attack
  let buffed ← runActions ready (⟨.player payer, .playCard setupId⟩ :: passBoth)
  let other ← announceAttack buffed nextId >>= finishDamage
  let finished ← runActions other passBoth
  let defending ← announceAttack finished attackId
  let link ← defending.combat.bind CombatChain.activeLink?
  let shielded := if hits then defending else
    (execPrim defending opponent attackId [] (.preventDamageOnce .controller (.const 3))).1
  let damaged ← finishDamage shielded
  let resolved ← if hits then resolveOne damaged else some damaged
  let regains ← runActions resolved passBoth
  let dormant ← announceAttack (finished.expireEffects .thisTurn) attackId >>= finishDamage
  return other.pendingTriggers.isEmpty && other.activeEffects.length == 2 &&
    defending.activeEffects.isEmpty && linkHasKeyword defending link .goAgain &&
    damaged.pendingTriggers.length == (if hits then 1 else 0) &&
    chantCount regains == (if hits then tokens else 0) &&
    (regains.poolOf payer).actionPoints == 1 && dormant.pendingTriggers.isEmpty

#guard nextRunebladeScenario 3 true == some true
#guard nextRunebladeScenario 2 true == some true
#guard nextRunebladeScenario 1 true == some true
#guard nextRunebladeScenario 3 false == some true

-- CRU148–CRU150 use the damage dealer's own arcane history at the point
-- when the hit trigger can fire (CR 6.6, 7.5, 8.5.3, 8.5.5).
private def accountArcane (state : GameState) (source : ObjId) (target : PlayerId)
    (available : Bool) : GameState :=
  if available then
    (applyDamageWithPrevention state target .arcane 1 (some (payer, source))).1
  else state

private def arcaneEnablesDiscard (power : Int) (arcane hit : Bool) : Option Bool := do
  let attack := attackFixture "Test arcane-conditional discard" power 1
  let card : CardDef :=
    { id := ⟨"simulation-arcane-discard-candidate"⟩
      front := { name := "Test discard candidate", types := [.action] } }
  let (holding, id) ← placeInHand (board [attack, card]) payer attack
  let (other, keep) ← placeInHand holding opponent card
  let (ready, target) ← placeInHand other opponent card
  let defending ← announceAttack ready id
  let afterArcane := accountArcane defending id payer arcane
  let ownsArcane := afterArcane.arcaneDamageThisTurn.any fun event =>
    event.controller == payer && event.amount > 0
  let warned := if ownsArcane then applyChainLinkMod afterArcane payer id [] (.obj .currentAttack)
    (.grantTrigger .onHitHero none (.prim (.discardChoice .defendingHero .any (.const 1))))
    .thisChainLink else afterArcane
  let shielded := if hit then warned else
    (execPrim warned opponent id [] (.preventDamageOnce .controller (.const power))).1
  let damaged ← finishDamage shielded
  let link ← damaged.combat.bind CombatChain.activeLink?
  let checked := ownsArcane == arcane && link.damageDealt == (if hit then power.toNat else 0) &&
    damaged.lifeOf payer == (if arcane then 29 else 30) && (damaged.poolOf payer).resources == 3
  if !arcane || !hit then return checked && damaged.pendingTriggers.isEmpty
  else
    let deciding ← resolveOne damaged
    let selected ← runActions deciding [⟨.player opponent, .pickDiscardCard target⟩]
    return checked && selected.zone (.player opponent .hand) == [keep] &&
      (selected.zone (.player opponent .graveyard)).length == 1

#guard arcaneEnablesDiscard 4 true true == some true
#guard arcaneEnablesDiscard 3 true true == some true
#guard arcaneEnablesDiscard 2 true true == some true
#guard arcaneEnablesDiscard 4 true false == some true
#guard arcaneEnablesDiscard 4 false true == some true

-- CRU151–CRU153 can gain Go Again before resolution even after damage,
-- while token creation requires a hit independently (CR 7.5, 7.6.2, 8.5.3).
private def arcaneGoAgainScenario (power : Int) (hit damageLate : Bool)
    (arcaneTarget : Option PlayerId) : Option Bool := do
  let base := attackFixture "Test arcane-enabled Go Again" power 1
  let attack := { base with front := { base.front with
    abilities := [.triggered .onHit false none none
      { body := .prim (.createToken .controller chant.id 1) }] } }
  let (ready, id) ← placeInHand (board [attack]) payer attack
  let before := if damageLate then ready else
    arcaneTarget.elim ready (fun target => accountArcane ready id target true)
  let defending ← announceAttack before id
  let shielded := if hit then defending else
    (execPrim defending opponent id [] (.preventDamageOnce .controller (.const power))).1
  let damaged ← finishDamage shielded
  let resolved ← if hit then resolveOne damaged else some damaged
  let after := if damageLate then
    arcaneTarget.elim resolved (fun target => accountArcane resolved id target true)
    else resolved
  let granted := if dealtArcane after then applyChainLinkMod after payer id [] (.obj .currentAttack)
    (.grantKeyword .goAgain) .thisChainLink else after
  let finished ← runActions granted passBoth
  let link ← finished.combat.bind CombatChain.activeLink?
  let expected := arcaneTarget == some opponent
  return link.hit == hit && chantCount finished == (if hit then 1 else 0) &&
    linkHasKeyword finished link .goAgain == expected &&
    (finished.poolOf payer).actionPoints == (if expected then 1 else 0)

#guard arcaneGoAgainScenario 4 true true (some opponent) == some true
#guard arcaneGoAgainScenario 3 true false (some opponent) == some true
#guard arcaneGoAgainScenario 2 true false none == some true
#guard arcaneGoAgainScenario 2 false false (some opponent) == some true
#guard arcaneGoAgainScenario 3 true true (some payer) == some true

-- CRU154–CRU156 reveal exactly the observed prefix, mint only for Runeblade
-- attack actions there, and allow reordering that prefix (CR 3.7, 8.5.17).
private def orderRevealedRuneblade (state : GameState) (count : Nat) (order : List ObjId) :
    Option (GameState × List Event) := do
  let zone := Zone.player payer .deck
  let deck := state.zone zone
  let seen := deck.take count
  if !seen.isPerm order then none else
    let reveals := seen.filterMap fun id =>
      (state.cardDefOf? id).map (fun card => Event.revealed payer id card.id)
    let eligible := seen.countP (fun id => (state.objectFace? id).any (cardFaceMatches runebladeAttack))
    return ((mint state eligible).setZone zone (order ++ deck.drop count), reveals)

private def runebladeRevealScenario (count : Nat) : Option Bool := do
  let attack := attackFixture "Test eligible revealed attack" 3 0
  let other := attackFixture "Test foreign revealed attack" 3 0
  let foreign := { other with front := { other.front with supertypes := [.generic] } }
  let nonAttack : CardDef :=
    { id := ⟨"simulation-revealed-nonattack"⟩
      front := { name := "Test Runeblade nonattack", types := [.action], supertypes := [runeblade] } }
  let spell : CardDef :=
    { id := ⟨"simulation-reveal-and-reorder-action"⟩
      front := { name := "Test reveal action", types := [.action], keywords := [.goAgain]
                 cost := some { actionPoints := 1, resources := 1 } } }
  let zone := Zone.player payer .deck
  let (bottom, bottomId) ← placeCard (board [attack, foreign, nonAttack, spell]) payer .deck attack
  let (withNonAttack, actionId) ← placeCard bottom payer .deck nonAttack
  let (withForeign, otherId) ← placeCard withNonAttack payer .deck foreign
  let (top, firstId) ← placeCard withForeign payer .deck attack
  let (ready, spellId) ← placeInHand top payer spell
  let prepared ← runActions ready (⟨.player payer, .playCard spellId⟩ :: passBoth)
  let deck := [firstId, otherId, actionId, bottomId]
  let values := [attack.id, foreign.id, nonAttack.id, attack.id]
  let order := (deck.take count).reverse
  let (reordered, log) ← orderRevealedRuneblade prepared count order
  return reordered.zone zone == order ++ deck.drop count &&
    log == ((deck.zip values).take count).map (fun (id, card) => .revealed payer id card) &&
    (reordered.poolOf payer).resources == 3 && (reordered.poolOf payer).actionPoints == 1 &&
    chantCount reordered == (if count >= 4 then 2 else if count > 0 then 1 else 0) &&
    (orderRevealedRuneblade ready count [bottomId]).isNone &&
    (orderRevealedRuneblade ready count []).isNone

#guard runebladeRevealScenario 3 == some true
#guard runebladeRevealScenario 2 == some true
#guard runebladeRevealScenario 1 == some true
#guard runebladeRevealScenario 4 == some true
#guard runebladeRevealScenario 5 == some true

end FabTest.CruRunebladeSimulations
