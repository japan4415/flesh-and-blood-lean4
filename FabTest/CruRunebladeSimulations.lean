module

import FabCards.CRU
meta import FabCards.CRU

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
private def healingSwordScenario : Option Bool := do
  let sword := FabCards.CRU.CRU_140
  let gain (state : GameState) (source : ObjId) (player : PlayerId) (amount : Int) :=
    (execPrim state payer source [] (.gainLife (.seated player) (.const amount))).1
  let initial := (board [sword]).setLife opponent 29
  let (ready, swordId) ← placeCard initial payer .weapon sword
  let blocked := gain ready swordId payer 2
  let caughtUp := gain ready swordId opponent 1
  let overtaken := gain caughtUp swordId opponent 2
  let leaderBlocked := gain overtaken swordId opponent 1
  let attacked ← runActions leaderBlocked
    (⟨.player payer, .attackWeapon swordId⟩ :: (passBoth ++ passBoth))
  let damaged ← finishDamage attacked
  let link ← damaged.combat.bind CombatChain.activeLink?
  let following := gain damaged swordId payer 1
  let destroyed := (destroyManyObjs following [swordId]).1
  let enabled := gain destroyed swordId payer 1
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
  let attack := FabCards.CRU.CRU_142_B
  let printedChant := FabCards.ARC.runechantToken
  let countChants (s : GameState) := controlledPermanentCount s payer printedChant.id
  let setup : CardDef :=
    { id := ⟨"simulation-nonattack-action-history"⟩
      front := { name := "Test non-attack action", types := [.action], keywords := [.goAgain]
                 cost := some { actionPoints := 1 } } }
  let (withAttack, attackId) ← placeInHand (board [attack, setup, printedChant]) payer attack
  let (ready, setupId) ← placeInHand withAttack payer setup
  let opened ← if nonAttack then runActions ready (⟨.player payer, .playCard setupId⟩ :: passBoth)
    else some ready
  let existing := if hasChant then (execPrim opened payer setupId [] (.createToken .controller printedChant.id 1)).1
    else opened
  let announced ← runActions existing [⟨.player payer, .playCard attackId⟩]
  let afterPrior ← if hasChant then do
      let [prior] ← some announced.pendingTriggers | none
      runActions announced ([⟨.player payer, .pickTriggerStart payer⟩,
        ⟨.player payer, .pickTrigger prior.id (some opponent)⟩] ++ passBoth)
    else some announced
  let boosted := if increase then applyChainLinkMod afterPrior payer setupId [] (.player .controller)
    (.addTokenCreation printedChant.id 1) .thisTurn else afterPrior
  let entered ← runActions boosted passBoth
  let queued := entered.pendingTriggers
  let choices := ⟨.player payer, .pickTriggerStart payer⟩ ::
    queued.map (fun trigger => (⟨.player payer, .pickTrigger trigger.id⟩ : Action))
  let stacked ← if queued.isEmpty then some entered else runActions entered choices
  let start ← runActions stacked (List.flatten (List.replicate (queued.length + 1) passBoth))
  let shielded := if hits then start else
    (execPrim start opponent attackId [] (.preventDamageOnce .controller (.const 4))).1
  let damaged ← finishDamage shielded
  let final ← if hits then resolveOne damaged else some damaged
  let scale := if increase then 2 else 1
  let expected := (if nonAttack then 1 else 0) + (if hasChant then 1 else 0)
  return dealtArcane entered == hasChant && countChants entered == 0 && queued.length == expected &&
    countChants start == expected * scale &&
    countChants final == (expected + if hits then 1 else 0) * scale &&
    (damaged.poolOf payer).resources == 1 &&
    final.lifeOf opponent == 30 - (if hasChant then 1 else 0) - (if hits then 4 else 0)

#guard threeCreationWindows true true true true == some true
#guard threeCreationWindows false true false false == some true
#guard threeCreationWindows true false true false == some true
#guard threeCreationWindows false false true false == some true

-- Rattle Bones declares a graveyard target before payment and grants permission only to its new banished object.
private def banishAndPlayScenario (asInstant : Bool) : Option Bool := do
  let spell := FabCards.CRU.CRU_143_R
  let attack := attackFixture "Test target attack" 4 1
  let base := attackFixture "Test other class attack" 4 1
  let wrong := { base with front := { base.front with supertypes := [.generic] } }
  let start := board [spell, attack, wrong]
  let (withSpell, spellId) ← placeInHand start payer spell
  let (withTarget, target) ← placeCard withSpell payer .graveyard attack
  let (withWrong, wrongClass) ← placeCard withTarget payer .graveyard wrong
  let (withOther, otherOwner) ← placeCard withWrong opponent .graveyard attack
  let (ready, another) ← placeCard withOther payer .graveyard attack
  let response := { ready.setPool payer { resources := 4 } with active := some opponent }
  let dealt := (applyDamageWithPrevention response opponent .arcane 1 (some (payer, spellId))).1
  let toSelf := (applyDamageWithPrevention response payer .arcane 1 (some (payer, spellId))).1
  let shielding := (execPrim response opponent spellId [] (.preventDamageOnce .controller (.const 1))).1
  let prevented := (applyDamageWithPrevention shielding opponent .arcane 1 (some (payer, spellId))).1
  let current := if asInstant then dealt else ready
  let choosing ← runActions current [⟨.player payer, .playCard spellId asInstant⟩]
  let pick (id : ObjId) : Action := ⟨.player payer, .pickObjectTarget id⟩
  let layer ← (choosing.zone .stack).head?
  let (stacked, events) ← (step 64 choosing (pick target)).toOption
  let (removed, _) ← moveObj stacked target (.player payer .deck)
  let escaped ← runActions removed passBoth
  let banished ← runActions stacked passBoth
  let [id] ← some (banished.zone (.player payer .banished)) | none
  let expired := banished.expireEffects .thisTurn
  let expectedPoints := if asInstant then 0 else 1
  let checked := !canPlayCard response payer spellId true && !canPlayCard toSelf payer spellId true &&
    !canPlayCard prevented payer spellId true && canPlayCard dealt payer spellId true &&
    !canPlayCard dealt payer spellId && (dealtArcane dealt) &&
    (legalFrameActions choosing).contains (pick another) &&
    (runActions choosing [pick wrongClass]).isNone && (runActions choosing [pick otherOwner]).isNone &&
    events.contains (.targetedGraveyardCard layer target) &&
    (escaped.zone (.player payer .banished)).isEmpty &&
    (banished.zone (.player payer .graveyard)).contains another &&
    (banished.poolOf payer).actionPoints == expectedPoints && (banished.poolOf payer).resources == 2 &&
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

-- CRU144 uses the live aura and the same prevention pipeline as combat and arcane damage.
private def runeBarrierScenario : Option Bool := do
  let aura := FabCards.CRU.CRU_144_Y
  let token := FabCards.ARC.runechantToken
  let strike := attackFixture "Test strike against the barrier" 2 0
  let variant : CardDef :=
    { id := ⟨"simulation-barrier-runechant-card"⟩
      front := { name := "Test card that counts as a Runechant", types := [.action], subtypes := [.aura]
                 abilities := [.static_ none .self_ .countsAsRunechant,
                   .replacement .standard (.selfWouldGoToGraveyard .any)
                     { body := .prim (.moveCard .self_ .deck .bottom true) }] } }
  let (ready, auraId) ← placeInHand (board [aura, token, strike, variant]) payer aura
  let coming ← runActions ready (⟨.player payer, .playCard auraId⟩ :: passBoth)
  let arena := Zone.player payer .permanent
  let permanent ← (coming.zone arena).head?
  let installed ← resolveOne coming
  let tokens (state : GameState) (player : PlayerId := payer) :=
    controlledPermanentCount state player token.id
  let enemies := createTokens installed opponent token.id 2
  let choices := controlledRunechants enemies payer
  let [kept, second, firstSpent, secondSpent] ← some choices | none
  let choose (id : Nat) : Action := ⟨.player payer, .pickReplacement (some id)⟩
  let damage (state : GameState) (target : PlayerId) (kind : DamageKind) (amount : Int) :
      Option GameState :=
    let effect := Effect.prim (.dealDamage kind (.seated target) (.const amount))
    let staged := { state with pending := [.run opponent ⟨0⟩ false [] [effect]] }
    ((advance 64 staged []).toOption).map Prod.fst
  let other ← damage enemies opponent .arcane 1
  let (withStrike, strikeId) ← placeInHand
    ({ installed with active := some opponent, pending := [.priority opponent 0] }.setPool opponent
      { actionPoints := 1 }) opponent strike
  let defending ← runActions withStrike
    (⟨.player opponent, .playCard strikeId⟩ :: (passBoth.reverse ++ passBoth.reverse))
  let combat ← runActions defending
    (⟨.player payer, .defendDone⟩ :: (passBoth.reverse ++ passBoth.reverse))
  let oneChosen ← runActions combat [choose firstSpent.n]
  let prevented ← runActions oneChosen [choose secondSpent.n]
  let link ← prevented.combat.bind CombatChain.activeLink?
  let partialDamage ← damage (createTokens prevented opponent token.id 2) payer .arcane 3
  let noTokens ← damage partialDamage payer .generic 1
  let another := (execPrim enemies payer permanent [] (.preventDamageOnce .controller (.const 1))).1
  let shield ← another.activeReplacements.getLast?
  let barrier ← (activeDamageReplacements another payer).find? fun effect =>
    match effect.action with | .permanentPrevent _ => true | _ => false
  let competing ← damage another payer .physical 1
  let ordinaryFirst ← runActions competing [choose shield.id]
  let tokenFirst ← runActions competing [choose barrier.id, choose firstSpent.n]
  let unpreventable ← damagePreventionFrame? enemies payer .physical 1 (preventable := false)
  let offered ← ((advance 64 { enemies with pending := [unpreventable] } []).toOption).map Prod.fst
  let bypassed ← runActions offered [choose secondSpent.n]
  let (withVariant, variantId) ← placeCard enemies payer .permanent variant
  let choosingVariant ← damage withVariant payer .generic 1
  let redirected ← runActions choosingVariant [choose variantId.n]
  let phase (state : GameState) (p : PlayerId) (turn : Nat) : Option GameState :=
    let staged := { state with turn, active := some p, pending := [.actionPhaseStart p] }
    ((advance 64 staged []).toOption).map Prod.fst
  let otherTurn ← phase enemies opponent 4
  let ownerTurn ← phase otherTurn payer 5
  let expired ← resolveOne ownerTurn
  let exposed ← damage expired payer .physical 1
  return tokens installed == 4 && tokens other opponent == 2 && other.lifeOf opponent == 29 &&
    legalFrameActions combat == choices.map (choose ∘ (·.n)) &&
    (runActions oneChosen [choose firstSpent.n]).isNone &&
    (runActions oneChosen [⟨.player payer, .pickReplacement none⟩]).isNone &&
    controlledRunechants oneChosen payer == choices &&
    controlledRunechants prevented payer == [kept, second] && link.damageDealt == 0 &&
    prevented.lifeOf payer == 30 && tokens partialDamage == 0 && tokens partialDamage opponent == 2 &&
    partialDamage.lifeOf payer == 29 && noTokens.lifeOf payer == 28 &&
    tokens ordinaryFirst == 4 && tokens tokenFirst == 3 &&
    bypassed.lifeOf payer == 29 && tokens bypassed == 3 &&
    redirected.lifeOf payer == 29 && tokens redirected == 4 &&
    (redirected.zone (.player payer .deck)).any (fun id =>
      (redirected.cardDefOf? id).any (·.id == variant.id)) &&
    otherTurn.pendingTriggers.isEmpty && !(expired.zone arena).contains permanent &&
    tokens expired == 4 && exposed.lifeOf payer == 29

#guard runeBarrierScenario == some true

private def runebladeAttack : CardFilter :=
  { CardFilter.attackAction with supertypes := [runeblade] }

-- CRU145–CRU147 attach both effects to the same next Runeblade attack
-- action, with the token effect requiring a hit (CR 6.2, 6.6, 7.5, 7.6.2).
private def nextRunebladeScenario (setup : CardDef) (tokens : Nat) (hits : Bool) : Option Bool := do
  let printedChant := FabCards.ARC.runechantToken
  let attack := attackFixture "Test Runeblade attack" 3 0
  let base := attackFixture "Test foreign-class attack" 3 0
  let next := { base with front := { base.front with supertypes := [.generic], keywords := [.goAgain] } }
  let (hand, setupId) ← placeInHand (board [printedChant, setup, attack, next]) payer setup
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
    controlledPermanentCount regains payer printedChant.id == (if hits then tokens else 0) &&
    (regains.poolOf payer).actionPoints == 1 && dormant.pendingTriggers.isEmpty

#guard nextRunebladeScenario FabCards.CRU.CRU_145_R 3 true == some true
#guard nextRunebladeScenario FabCards.CRU.CRU_146_Y 2 true == some true
#guard nextRunebladeScenario FabCards.CRU.CRU_147_B 1 true == some true
#guard nextRunebladeScenario FabCards.CRU.CRU_145_R 3 false == some true

-- CRU148–CRU150 use the damage dealer's own arcane history at the point
-- when the hit trigger can fire (CR 6.6, 7.5, 8.5.3, 8.5.5).
private def accountArcane (state : GameState) (source : ObjId) (target : PlayerId)
    (available : Bool) : GameState :=
  if available then
    (applyDamageWithPrevention state target .arcane 1 (some (payer, source))).1
  else state

private def arcaneEnablesDiscard (attack : CardDef) (arcane hit : Bool) : Option Bool := do
  let power ← attack.front.power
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
  let shielded := if hit then afterArcane else
    (execPrim afterArcane opponent id [] (.preventDamageOnce .controller (.const power))).1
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

#guard arcaneEnablesDiscard FabCards.CRU.CRU_148_R true true == some true
#guard arcaneEnablesDiscard FabCards.CRU.CRU_149_Y true true == some true
#guard arcaneEnablesDiscard FabCards.CRU.CRU_150_B true true == some true
#guard arcaneEnablesDiscard FabCards.CRU.CRU_148_R true false == some true
#guard arcaneEnablesDiscard FabCards.CRU.CRU_148_R false true == some true

-- CRU151–CRU153 can gain Go Again before resolution even after damage,
-- while token creation requires a hit independently (CR 7.5, 7.6.2, 8.5.3).
private def arcaneGoAgainScenario (attack : CardDef) (hit damageLate : Bool)
    (arcaneTarget : Option PlayerId) : Option Bool := do
  let power ← attack.front.power
  let printedChant := FabCards.ARC.runechantToken
  let (ready, id) ← placeInHand (board [attack, printedChant]) payer attack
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
  let finished ← runActions after passBoth
  let link ← finished.combat.bind CombatChain.activeLink?
  let expected := arcaneTarget == some opponent
  return link.hit == hit && controlledPermanentCount finished payer printedChant.id == (if hit then 1 else 0) &&
    linkHasKeyword finished link .goAgain == expected &&
    (finished.poolOf payer).actionPoints == (if expected then 1 else 0)

#guard arcaneGoAgainScenario FabCards.CRU.CRU_151_R true true (some opponent) == some true
#guard arcaneGoAgainScenario FabCards.CRU.CRU_152_Y true false (some opponent) == some true
#guard arcaneGoAgainScenario FabCards.CRU.CRU_153_B true false none == some true
#guard arcaneGoAgainScenario FabCards.CRU.CRU_153_B false false (some opponent) == some true
#guard arcaneGoAgainScenario FabCards.CRU.CRU_152_Y true true (some payer) == some true

-- The revealed prefix is public and only those cards can be reordered.
private def runebladeRevealScenario (spell : CardDef) (count : Nat) (short : Bool := false) :
    Option Bool := do
  let attack := attackFixture "Test eligible revealed attack" 3 0
  let other := attackFixture "Test foreign revealed attack" 3 0
  let foreign := { other with front := { other.front with supertypes := [.generic] } }
  let nonAttack : CardDef :=
    { id := ⟨"simulation-revealed-nonattack"⟩
      front := { name := "Test Runeblade nonattack", types := [.action], supertypes := [runeblade] } }
  let token := FabCards.ARC.ARC_112
  let zone := Zone.player payer .deck
  let base := board [attack, foreign, nonAttack, spell, token]
  let (bottom, bottomId) ← placeCard base payer .deck attack
  let (withNonAttack, actionId) ← placeCard bottom payer .deck nonAttack
  let (withForeign, otherId) ← placeCard withNonAttack payer .deck foreign
  let (top, firstId) ← placeCard withForeign payer .deck attack
  let (ready, spellId) ← placeInHand (if short then bottom else top) payer spell
  let announced ← runActions ready [⟨.player payer, .playCard spellId⟩, ⟨.player payer, .pass⟩]
  let (prepared, log) ← (step 64 announced ⟨.player opponent, .pass⟩).toOption
  let deck := if short then [bottomId] else [firstId, otherId, actionId, bottomId]
  let values := if short then [attack.id] else [attack.id, foreign.id, nonAttack.id, attack.id]
  let viewed := deck.take count
  let order := viewed.reverse
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let selecting := viewed.length > 1
  let reordered ← if selecting then runActions prepared (order.map (pick ∘ some) ++ [pick none])
    else some prepared
  let reveals := log.filter fun | .revealed .. => true | _ => false
  return reordered.zone zone == order ++ deck.drop count &&
    reveals == ((deck.zip values).take count).map (fun (id, card) => .revealed payer id card) &&
    !(legalActions prepared).contains (pick (some bottomId)) &&
    !(legalActions prepared).contains (pick none) &&
    (reordered.poolOf payer).resources == 3 && (reordered.poolOf payer).actionPoints == 1 &&
    controlledPermanentCount prepared payer token.id == 1 &&
    controlledPermanentCount reordered payer token.id == 1

#guard runebladeRevealScenario FabCards.CRU.CRU_154_R 3 == some true
#guard runebladeRevealScenario FabCards.CRU.CRU_155_Y 2 == some true
#guard runebladeRevealScenario FabCards.CRU.CRU_156_B 1 == some true
#guard runebladeRevealScenario FabCards.CRU.CRU_154_R 3 true == some true

end FabTest.CruRunebladeSimulations
