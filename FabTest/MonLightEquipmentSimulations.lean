module

import FabTest.CruSimulationFixtures
import Fab.Rules.Advanced
import FabCards.MON
meta import FabTest.CruSimulationFixtures
meta import Fab.Rules.Advanced
meta import FabCards.MON

/-! # Monarch Light counters, damage modifiers, and equipment -/

namespace FabTest.MonLightEquipmentSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 2, resources := 6 }

private def instant (name : String) (cost : Nat) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.instant], cost := some { resources := cost } } }

private def strike (name : String) (power defense : Int) (shadow : Bool := false) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power,
               defense := some defense, cost := some { actionPoints := 1 }
               supertypes := if shadow then [.talent .shadow] else [.generic] } }

private def play (player : PlayerId) (id : ObjId) : Action := ⟨.player player, .playCard id⟩

private def beginAttack (state : GameState) (id : ObjId) : Option GameState :=
  runActions state (play payer id :: (passBoth ++ passBoth))

private def activeLink (state : GameState) : Option ChainLink :=
  state.combat.bind CombatChain.activeLink?

private def finishDamage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def cardIn (state : GameState) (player : PlayerId) (zone : ZoneKind) (card : CardDef) : Bool :=
  (state.zone (.player player zone)).any fun id => (state.cardDefOf? id).any (·.id == card.id)

private def installEffect (state : GameState) (source target : ObjId) (player : PlayerId)
    (op : EffectOp) (duration : Duration) : GameState :=
  let effect : ContinuousEffect :=
    { id := state.nextTimestamp, source, controller := player, target := .obj target, op,
      duration, timestamp := ⟨state.nextTimestamp⟩ }
  { state with activeEffects := effect :: state.activeEffects, nextTimestamp := state.nextTimestamp + 1 }

private def runEffect (state : GameState) (player : PlayerId) (source : ObjId)
    (effects : List Effect) : Option GameState :=
  ((advance 64 { state with pending := .run player source false [] effects :: state.pending } []).toOption).map Prod.fst

-- MON069–MON071 budget the selected distribution on resolution, then remove
-- every power counter from the controller's weapons at the beginning of their end phase.
private def glistenScenario (spell : CardDef) (limit first second : Nat) (offTurn : Bool) : Option Bool := do
  let weapon : CardDef :=
    { id := ⟨"simulation-counter-weapon"⟩
      front := { name := "Test weapon", types := [.weapon], subtypes := [.sword], power := some 2 } }
  let temporary := { instant "simulation-temporary-weapon" 0 with front :=
    { name := "Test temporary weapon", types := [.instant], subtypes := [.aura] } }
  let (holding, id) ← placeInHand (table [spell, weapon, temporary]) payer spell
  let (equipped, left) ← placeCard holding payer .weapon weapon
  let (withAura, right) ← placeCard equipped payer .permanent temporary
  let (withRival, rival) ← placeCard withAura opponent .weapon weapon
  let modified := installEffect withRival left right payer (.addType .weapon) .thisActionPhase
  let turnPlayer := if offTurn then opponent else payer
  let ready := [left, right, rival].foldl (fun s k => updateSingleObject s k (·.addCounterVal .plusOnePower 1))
    { modified with active := some turnPlayer, pending := [.priority turnPlayer 0] }
  let pick (target : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard target⟩
  let start := if offTurn then [⟨.player opponent, .pass⟩] else []
  let paid ← runActions ready (start ++ play payer id :: passBoth)
  let full ← runActions paid (List.replicate limit (pick (some left)))
  let chosen ← runActions paid (List.replicate first (pick (some left)) ++ List.replicate second (pick (some right)))
  let resolved ← runActions chosen [pick none]
  let count (state : GameState) (object : ObjId) :=
    (state.obj? object).map (·.counterCount .plusOnePower)
  let staged ← if offTurn then
    (microStep { resolved with pending := [.endPhaseStart opponent] }).map Prod.fst
    else some resolved
  let (armed, later) ← placeCard staged payer .weapon weapon
  let staged := updateSingleObject armed later (fun obj => (obj.addCounterVal .plusOnePower 2).addCounterVal .aim 1)
  let opening ← ((advance 64 { staged with active := some payer, pending := [.endPhaseStart payer] } []).toOption).map Prod.fst
  let [trigger] ← some opening.pendingTriggers | none
  let ended ← runActions opening [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  return (paid.poolOf payer).resources == 4 && (runActions full [pick (some left)]).isNone &&
    (runActions paid [pick (some rival)]).isNone && count chosen left == some 1 &&
    staged.pendingTriggers.isEmpty && staged.delayedTriggers.length == 1 &&
    count staged left == some (first + 1) && opening.delayedTriggers.isEmpty &&
    count resolved left == some (first + 1) && count resolved right == some (second + 1) &&
    count ended left == some 0 && count ended right == some (second + 1) && count ended rival == some 1 &&
    count ended later == some 0 && (ended.obj? later).map (·.counterCount .aim) == some 1

#guard glistenScenario FabCards.MON.MON_069_R 4 2 2 false == some true
#guard glistenScenario FabCards.MON.MON_070_Y 3 3 0 false == some true
#guard glistenScenario FabCards.MON.MON_071_B 2 0 0 true == some true

-- MON075–MON077 use the opponent's current-turn banishment events while this
-- card is defending, even if cards have already moved out of banished.
private def beliefScenario (guard : CardDef) (additional : Nat) (opponentBanished : Bool) : Option Bool := do
  let attack := strike "simulation-testing-defense" 6 3
  let recipient := if opponentBanished then payer else opponent
  let (holding, id) ← placeInHand (table [attack, guard]) payer attack
  let (withGuard, defender) ← placeInHand holding opponent guard
  let (withReserve, reserve) ← placeInHand withGuard opponent guard
  let (withCards, toBanish) ← (List.range (2 + additional)).foldlM (fun (state, ids) _ => do
    let (s, next) ← placeCard state recipient .graveyard attack
    some (s, next :: ids)) (withReserve, [])
  let defending ← beginAttack withCards id
  let blocked ← runActions defending [⟨.player opponent, .defendCard defender⟩]
  let link ← activeLink blocked
  let (banished, events) ← toBanish.foldlM (fun (state, history) selected => do
    let (moved, _, logged) ← banishOne state selected true
    some (moved, history ++ logged)) (blocked, [])
  let first ← (banished.zone (.player recipient .banished)).head?
  let (movedOut, _) ← moveRuleObj banished first (.player recipient .graveyard) .top false
  let count := events.countP fun
    | .banished player _ _ _ => player == recipient
    | _ => false
  let damaged ← finishDamage movedOut
  let defense := if additional > 0 && opponentBanished then 4 else 2
  return objEffectiveDefense withCards defender == some 2 && linkTotalDefense blocked link == 2 &&
    count == 2 + additional && movedOut.cardsEnteredBanishedThisTurn.count recipient == count &&
    (movedOut.zone (.player recipient .banished)).length == count - 1 &&
    objEffectiveDefense movedOut reserve == some 2 &&
    linkTotalDefense movedOut link == defense && damaged.lifeOf opponent == 14 + Int.ofNat defense

#guard [FabCards.MON.MON_075_R, FabCards.MON.MON_076_Y, FabCards.MON.MON_077_B].all fun card =>
  [0, 1, 2].all fun additional => [true, false].all fun rival =>
    beliefScenario card additional rival == some true

-- MON084–MON086 announce the attacking or defending attack action before
-- discounting the instant. Negative power is retained until combat reads it.
private def beamScenario (spell : CardDef) (loss : Nat) (shadow onDefense : Bool) : Option Bool := do
  let attacker := strike "simulation-beam-attacking-card" 1 3 (shadow && !onDefense)
  let defender := strike "simulation-beam-defending-card" 1 1 (shadow && onDefense)
  let (withAttack, attackId) ← placeInHand (table [spell, attacker, defender]) payer attacker
  let (withSpell, spellId) ← placeInHand withAttack payer spell
  let (ready, blockId) ← placeInHand withSpell opponent defender
  let defending ← beginAttack ready attackId
  let blocked ← runActions defending [⟨.player opponent, .defendCard blockId⟩, ⟨.player opponent, .defendDone⟩]
  let link ← activeLink blocked
  let source ← link.attack
  let [guard] ← some link.defending | none
  let target := if onDefense then guard else source
  let declaring ← runActions blocked [play payer spellId]
  let choose (id : ObjId) : Action := ⟨.player payer, .pickObjectTarget id⟩
  let (paid, events) ← (step 64 declaring (choose target)).toOption
  let [layer] := paid.zone .stack | none
  let resolved ← runActions paid passBoth
  let boosted := installEffect resolved layer target payer (.addPower 3) .thisChainLink
  return !canPlayCard ready payer spellId &&
    (legalActions declaring).contains (choose source) && (legalActions declaring).contains (choose guard) &&
    events.contains (.targetedCombatCard layer target) &&
    (declaring.poolOf payer).resources == 6 && (paid.poolOf payer).resources == (if shadow then 6 else 5) &&
    (resolved.characteristics target).bind (·.power) == some (1 - Int.ofNat loss) &&
    (boosted.characteristics target).bind (·.power) == some (4 - Int.ofNat loss) &&
    linkTotalDefense resolved link == 1 &&
    linkAttackPower resolved link == (if onDefense then 1 else 1 - loss) &&
    cardIn resolved payer .graveyard spell

#guard [(FabCards.MON.MON_084_R, 3), (FabCards.MON.MON_085_Y, 2), (FabCards.MON.MON_086_B, 1)].all
  fun (spell, loss) => [true, false].all fun shadow => [true, false].all fun defender =>
    beamScenario spell loss shadow defender == some true

-- An earlier attack still on the open combat chain remains a legal target.
private def beamEarlierLinkScenario : Option Bool := do
  let spell := FabCards.MON.MON_084_R
  let base := strike "simulation-beam-earlier-link" 4 2 true
  let first := { base with front := { base.front with keywords := [.goAgain] } }
  let second := strike "simulation-beam-active-link" 2 2
  let (withFirst, firstId) ← placeInHand (table [spell, first, second]) payer first
  let (withSecond, secondId) ← placeInHand withFirst payer second
  let (ready, spellId) ← placeInHand withSecond payer spell
  let attacking ← beginAttack ready firstId
  let earlier ← activeLink attacking
  let previous ← earlier.attack
  let damaged ← finishDamage attacking
  let resolvedFirst ← runActions damaged passBoth
  let next ← beginAttack resolvedFirst secondId
  let active ← activeLink next
  let reaction ← runActions next [⟨.player opponent, .defendDone⟩]
  let declared ← runActions reaction [play payer spellId]
  let target : Action := ⟨.player payer, .pickObjectTarget previous⟩
  let resolved ← runActions declared (target :: passBoth)
  return (legalActions declared).contains target &&
    (resolved.characteristics previous).bind (·.power) == some 1 &&
    linkAttackPower resolved active == 2 && (resolved.poolOf payer).resources == 6

#guard beamEarlierLinkScenario == some true

-- MON087 looks at the opposing hero's talent and the life totals on
-- resolution. The damage bonus is independent from the caster's life total.
private def rayScenario (shadow lower : Bool) : Option Bool := do
  let spell := instant "simulation-shadow-hero-conditional-instant" 1
  let attack := strike "simulation-ray-supported-attack" 3 3
  let hero : CardDef :=
    { id := ⟨"simulation-shadow-hero"⟩
      front := { name := "Test opposing hero", types := [.hero],
                 supertypes := if shadow then [.talent .shadow] else [.generic] } }
  let (seated, opposingHero) ← placeCard (table [spell, attack, hero]) opponent .hero hero
  let (holding, id) ← placeInHand seated payer spell
  let (withFirst, first) ← placeInHand holding payer attack
  let (ready, second) ← placeInHand withFirst payer attack
  let paid ← runActions ready [play payer id]
  let [layer] ← some (paid.zone .stack) | none
  let responding := if lower then paid.setLife payer 19 else paid
  let eligible := (responding.characteristics opposingHero).any (·.supertypes.contains (.talent .shadow))
  let reward := if eligible && responding.lifeOf payer < responding.lifeOf opponent then
    Effect.prim (.moveCard .self_ .soul .top false) else .nop
  let boost := if eligible then Effect.grant (.allAttacks .any) (.addPower (.const 1)) .thisTurn else .nop
  let info := paid.layerMeta.getD layer.n { controller := payer }
  let stagedInfo := { info with triggerEffect := some (.seqL [boost, reward]) }
  let staged := { responding with layerMeta := responding.layerMeta.insert layer.n stagedInfo }
  let resolved ← runActions staged passBoth
  let attacking ← beginAttack resolved first
  let link ← activeLink attacking
  let damage ← finishDamage attacking
  let finalized ← runActions damage passBoth
  let later ← beginAttack finalized second
  let next ← activeLink later
  let base := if shadow then 4 else 3
  return cardIn resolved payer .soul spell == (shadow && lower) &&
    cardIn resolved payer .graveyard spell == !(shadow && lower) &&
    (resolved.poolOf payer).resources == 5 && linkAttackPower attacking link == base &&
    linkAttackPower later next == base && damage.lifeOf opponent == 20 - Int.ofNat base &&
    (resolved.expireEffects .thisTurn).activeEffects.isEmpty

#guard rayScenario true true == some true
#guard rayScenario true false == some true
#guard rayScenario false true == some true

-- MON060 modifies assets as each Light card pays a cost.
private def vestigeScenario (light addSoul : Bool) (chi : Bool := false) (faceDown : Bool := false) :
    Option Bool := do
  let armor := FabCards.MON.MON_060
  let payment : CardDef :=
    { id := ⟨"simulation-pitch-one-card"⟩
      front := { name := "Test pitch card", types := [.action], pitch := some 1, color := some .red,
                 pitchAsset := if chi then .chi else .resource,
                 supertypes := if light then [.talent .light] else [.generic] } }
  let base := strike "simulation-pay-with-vestige-attack" 4 2
  let expectedBonus := light && addSoul && !faceDown
  let cost := if expectedBonus then 4 else 2
  let attack := { base with front := { base.front with cost := some { resources := cost, actionPoints := 1 } } }
  let honest := (table [armor, attack, payment]).setPool payer { actionPoints := 1 }
  let (equipped, source) ← placeCard honest payer .chest armor
  let (holding, id) ← placeInHand equipped payer attack
  let (one, first) ← placeInHand holding payer payment
  let (two, second) ← placeInHand one payer payment
  let (ready, marker) ← placeCard two payer (if addSoul then .hand else .soul) payment
  let ready := updateSingleObject ready source (fun obj => { obj with faceDown })
  let prepared ← if addSoul then do
    let (withSoul, placed, _) ← putIntoSoul ready payer marker
    let (withoutSoul, _, _) ← banishOne withSoul placed false
    some withoutSoul
    else some ready
  let announcing ← runActions prepared [play payer id]
  let pick (card : ObjId) : Action := ⟨.player payer, .pitchCard card⟩
  let (afterOne, firstEvents) ← (step 64 announcing (pick first)).toOption
  let (afterTwo, secondEvents) ← (step 64 afterOne (pick second)).toOption
  let resources := if expectedBonus then 2 else if chi then 0 else 1
  let chiPaid := if chi && !expectedBonus then 1 else 0
  let paid (events : List Event) : Bool := events.any fun
    | .pitched player _ r c => player == payer && r == resources && c == chiPaid
    | _ => false
  return potentialResourceEnergy announcing payer ==
      ((announcing.zone (.player payer .hand)).length * (resources + chiPaid)) &&
    (afterOne.poolOf payer).resources == resources && (afterOne.poolOf payer).chi == chiPaid &&
    paid firstEvents && paid secondEvents &&
    (afterTwo.poolOf payer).totalEnergy == 0 && (afterTwo.poolOf payer).actionPoints == 0 &&
    (afterTwo.zone (.player payer .pitch)).length == 2 && (afterTwo.zone .stack).length == 1 &&
    (runActions afterTwo [pick second]).isNone && ((soulCount prepared payer == 0) == addSoul)

#guard vestigeScenario true true == some true
#guard vestigeScenario true false == some true
#guard vestigeScenario false true == some true
#guard vestigeScenario true true true == some true
#guard vestigeScenario true false true == some true
#guard vestigeScenario true true false true == some true

private def spellvoid (state : GameState) (source : ObjId) (cap : Nat)
    (kind : DamageKind) (damage : Nat) (accept : Bool) : GameState :=
  let installed := (state.locate source).any (·.isArena) &&
    (state.characteristics source).any (fun c => c.controller == payer && c.keywords.contains (.spellvoid cap))
  let prevention : ReplacementEffect :=
    { id := 1, source, controller := payer, stage := .prevention, action := .spellvoidPrevent cap,
      optional := true }
  let result := applyReplacementPipeline (if accept then [1] else [])
    (if installed then [prevention] else []) { event := .damage payer kind damage }
  (settleDamage state payer kind result).1

-- MON061 uses destruction for its instant and can separately be sacrificed to
-- Spellvoid. Only a selected Light card makes the instant draw a replacement.
private def haloScenario (light hasPayment : Bool) : Option Bool := do
  let armor := FabCards.MON.MON_061
  let base := strike "simulation-halo-soul-selection" 1 2
  let offering := { base with front := { base.front with
    supertypes := if light then [.talent .light] else [.generic] } }
  let deckCard := strike "simulation-halo-draw" 2 2
  let (starting, payment) ← placeCard (table [offering, deckCard, armor]) payer
    (if hasPayment then .hand else .arsenal) offering
  let (withDeck, _) ← placeCard starting payer .deck deckCard
  let (ready, source) ← placeCard withDeck payer .head armor
  let use : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let paid ← runActions ready [use]
  let choosing ← runActions paid passBoth
  let pick (card : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard card⟩
  let resolved ← if hasPayment then runActions choosing [pick (some payment), pick none] else some choosing
  let prevented := spellvoid ready source 2 .arcane 1 true
  let next := spellvoid prevented source 2 .arcane 1 true
  let physical := spellvoid ready source 2 .physical 1 true
  let declined := spellvoid ready source 2 .arcane 1 false
  return (paid.poolOf payer).resources == 5 && cardIn paid payer .graveyard armor &&
    (legalActions choosing).contains (pick (some payment)) == hasPayment &&
    !(legalActions choosing).contains (pick none) && !resolved.chargedThisTurn.contains payer &&
    !cardIn paid payer .soul offering && cardIn resolved payer .soul offering == hasPayment &&
    cardIn resolved payer .hand deckCard == (light && hasPayment) &&
    cardIn resolved payer .arsenal offering == !hasPayment &&
    prevented.lifeOf payer == 20 && cardIn prevented payer .graveyard armor && next.lifeOf payer == 19 &&
    physical.lifeOf payer == 19 && physical.locate source == some (.player payer .head) &&
    declined.lifeOf payer == 19 && declined.locate source == some (.player payer .head)

#guard haloScenario true true == some true
#guard haloScenario false true == some true
#guard haloScenario true false == some true

private def illusionistAttack (name : String) (power : Int) : CardDef :=
  let base := strike name power 3
  { base with front := { base.front with supertypes := [.class_ .illusionist], keywords := [.phantasm] } }

-- MON090 protects only the next matching attack. Keep the loss attached to
-- that attack through its stack-to-chain move and use the normal Phantasm check.
private def dreamScenario : Option Bool := do
  let equipment := FabCards.MON.MON_090
  let attack := illusionistAttack "simulation-protected-strike" 5
  let plain := strike "simulation-unrelated-strike" 2 2
  let unrelated := { plain with front := { plain.front with keywords := [.goAgain, .phantasm] } }
  let wall := strike "simulation-six-power-defender" 6 1
  let start := (table [equipment, attack, unrelated, wall]).setPool payer { resources := 3, actionPoints := 3 }
  let (installed, source) ← placeCard start payer .arms equipment
  let (withOther, other) ← placeInHand installed payer unrelated
  let (withFirst, first) ← placeInHand withOther payer attack
  let (withSecond, second) ← placeInHand withFirst payer attack
  let (withWall, blocker1) ← placeInHand withSecond opponent wall
  let (ready, blocker2) ← placeInHand withWall opponent wall
  let (one, vanilla) ← do
    let resolved ← runActions ready (⟨.player payer, .activateAbility source 0 none⟩ :: passBoth)
    let defending ← beginAttack resolved other
    let link ← activeLink defending
    let damaged ← finishDamage defending
    let closed ← runActions damaged (passBoth ++ passBoth)
    some (closed, linkHasKeyword defending link .phantasm)
  let paid ← runActions one [play payer first]
  let [layer] ← some (paid.zone .stack) | none
  let qualifying := (paid.objectFace? layer).any
    (cardFaceMatches { CardFilter.attackAction with supertypes := [.class_ .illusionist] })
  let suppressed := (paid.characteristics layer).any (fun chars => !chars.keywords.contains .phantasm) &&
    paid.activeEffects.any (fun effect => effect.target == .playTrackedCard layer && effect.op == .suppressPhantasm)
  let gain : ContinuousEffect :=
    { id := paid.nextTimestamp, source, controller := payer, target := .arsenalCard layer
      op := .grantKeyword .phantasm, duration := .thisChainLink, timestamp := ⟨paid.nextTimestamp⟩ }
  let prepared := { paid with activeEffects := gain :: paid.activeEffects, nextTimestamp := paid.nextTimestamp + 1 }
  let defending ← runActions prepared (passBoth ++ passBoth)
  let link ← activeLink defending
  let blocked ← runActions defending [⟨.player opponent, .defendCard blocker1⟩]
  let damage ← finishDamage blocked
  let closed ← runActions damage (passBoth ++ passBoth)
  let [spentAttack] ← some ((closed.zone (.player payer .graveyard)).filter fun obj =>
    (closed.cardDefOf? obj).any (·.id == attack.id)) | none
  let next ← beginAttack closed second
  let nextLink ← activeLink next
  let nextBlock ← runActions next [⟨.player opponent, .defendCard blocker2⟩]
  let popped ← runActions nextBlock (⟨.player opponent, .defendDone⟩ :: passBoth)
  let voided := spellvoid ready source 1 .arcane 2 true
  return qualifying && suppressed && vanilla && cardIn one payer .graveyard equipment &&
    !linkHasKeyword defending link .phantasm && !phantasmTriggered blocked link &&
    damage.lifeOf opponent == 14 && (closed.characteristics spentAttack).any (·.keywords.contains .phantasm) &&
    linkHasKeyword next nextLink .phantasm && popped.combat.isNone && popped.lifeOf opponent == 14 &&
    voided.lifeOf payer == 19 && cardIn voided payer .graveyard equipment

#guard dreamScenario == some true

-- Phantasmify adds Illusionist to an otherwise generic attack at the same play event.
private def dreamPhantasmifyScenario : Option Bool := do
  let equipment := FabCards.MON.MON_090
  let preparation := FabCards.MON.MON_095_R
  let attack := strike "simulation-dream-phantasmify-attack" 4 0
  let state := (table [equipment, preparation, attack]).setPool payer { resources := 4, actionPoints := 3 }
  let (installed, source) ← placeCard state payer .arms equipment
  let (holding, spell) ← placeInHand installed payer preparation
  let (ready, attackId) ← placeInHand holding payer attack
  let prepared ← runActions ready
    ([⟨.player payer, .activateAbility source 0⟩] ++ passBoth ++ [play payer spell] ++ passBoth)
  let defending ← beginAttack prepared attackId
  let link ← activeLink defending
  let id ← link.attack
  return (defending.characteristics id).any (·.supertypes.contains (.class_ .illusionist)) &&
    linkAttackPower defending link == 9 && !linkHasKeyword defending link .phantasm

#guard dreamPhantasmifyScenario == some true

-- MON091 changes the defender's hand before they can declare defense. An
-- ensuing Phantasm destruction does not undo the already-resolved hand change.
private def handSwapScenario (hasHand hasDeck : Bool) : Option Bool := do
  let card := FabCards.MON.MON_091_R
  let toBottom := strike "simulation-hand-card-picked-by-attacker" 4 1
  let newCard := strike "simulation-defender-new-hand-card" 6 1
  let base := (table [card, toBottom, newCard]).setPool payer { resources := 3, actionPoints := 1 }
  let seeded ← if hasDeck then (placeCard base opponent .deck newCard).map Prod.fst else some base
  let (setup, chosen) ← if hasHand then do
    let (s, id) ← placeInHand seeded opponent toBottom
    some (s, some id)
    else some (seeded, none)
  let (ready, id) ← placeInHand setup payer card
  let announced ← runActions ready [play payer id]
  let attacking ← runActions announced passBoth
  let choosing ← resolveSingleTrigger attacking
  let pick (p : PlayerId) (card : Option ObjId) : Action := ⟨.player p, .pickShuffleCard card⟩
  let replaced ← match chosen with
    | some card => runActions choosing [pick payer (some card), pick payer none]
    | none => some choosing
  let defending ← runActions replaced passBoth
  let observed := cardIn announced opponent .hand toBottom == hasHand &&
    attacking.pendingTriggers.length == 1 && !(legalActions choosing).contains (pick payer none) &&
    chosen.all (fun card => (legalActions choosing).contains (pick payer (some card)) &&
      !(legalActions choosing).contains (pick opponent (some card))) &&
    cardIn defending opponent .hand newCard == hasDeck &&
    cardIn defending opponent .hand toBottom == (hasHand && !hasDeck) &&
    cardIn defending opponent .deck toBottom == (hasHand && hasDeck)
  if hasDeck then do
    let [blocker] ← some (defending.zone (.player opponent .hand)) | none
    let blocking ← runActions defending [⟨.player opponent, .defendCard blocker⟩]
    let popped ← runActions blocking (⟨.player opponent, .defendDone⟩ :: passBoth)
    return observed && popped.combat.isNone && popped.lifeOf opponent == 20 &&
      cardIn popped opponent .deck toBottom == hasHand && cardIn popped payer .graveyard card
  else do
    let damaged ← finishDamage defending
    return observed && damaged.lifeOf opponent == 11 && (defending.poolOf payer).resources == 0

#guard handSwapScenario true true == some true
#guard handSwapScenario true false == some true
#guard handSwapScenario false true == some true
#guard handSwapScenario false false == some true

private def phantasmaclasmAllyScenario : Option Bool := do
  let attack := FabCards.MON.MON_091_R
  let ally := FabCards.MON.MON_220
  let filler := strike "simulation-phantasmaclasm-ally-filler" 6 3
  let drawn := strike "simulation-phantasmaclasm-ally-drawn" 2 2
  let (holding, card) ← placeInHand (table [attack, ally, filler, drawn]) payer attack
  let (withHand, hand) ← placeInHand holding opponent filler
  let (withDeck, _) ← placeCard withHand opponent .deck drawn
  let (ready, target) ← placeCard withDeck opponent .permanent ally
  let attacking ← runActions ready ([play payer card, ⟨.player payer, .pickObjectTarget target⟩] ++ passBoth)
  let choosing ← resolveSingleTrigger attacking
  let resolved ← runActions choosing [⟨.player payer, .pickShuffleCard (some hand)⟩,
    ⟨.player payer, .pickShuffleCard none⟩]
  let link ← activeLink resolved
  return link.attackRecipient == some (.ally target) &&
    cardIn resolved opponent .hand drawn && cardIn resolved opponent .deck filler

#guard phantasmaclasmAllyScenario == some true

private def footwear : CardDef :=
  { id := ⟨"simulation-phantasm-footwear"⟩
    front := { name := "Test illusionist footwear", types := [.equipment], subtypes := [.legs]
               supertypes := [.class_ .illusionist], defense := some 0 } }

-- MON089 sets base defense without clearing any negative defense counter.
-- A high-power non-Illusionist attack destroys the boots only at close.
private def footwearDefense (power : Int) (illusionist pay debuffed : Bool) : Option Bool := do
  let base := strike "simulation-attack-against-footwear" power 3
  let attack := if illusionist then { base with front := { base.front with supertypes := [.class_ .illusionist] } } else base
  let board := (table [footwear, attack]).setPool opponent { resources := 2 }
  let (equipped, source) ← placeCard board opponent .legs footwear
  let (ready, id) ← placeInHand equipped payer attack
  let configured := if debuffed then updateSingleObject ready source (·.addCounterVal .minusOneDefense 1) else ready
  let defending ← beginAttack configured id
  let block ← runActions defending [⟨.player opponent, .defendCard source⟩]
  let link ← activeLink block
  let adjusted := if pay then
    let paid := block.setPool opponent { resources := 1 }
    installEffect paid source source opponent (.setBaseDefense 1) .thisTurn else block
  let damage ← finishDamage adjusted
  let resolved ← runActions damage passBoth
  let closed ← runActions resolved passBoth
  let shatters := !illusionist && power >= 6
  let after := if shatters then (destroyObjToGraveyard closed source).1 else closed
  let defense := if pay && !debuffed then 1 else 0
  return linkTotalDefense adjusted link == defense && (adjusted.poolOf opponent).resources == (if pay then 1 else 2) &&
    damage.lifeOf opponent == 20 - power + Int.ofNat defense &&
    resolved.locate source == some .combatChain && cardIn after opponent .graveyard footwear == shatters &&
    (after.locate source == some (.player opponent .legs)) == !shatters &&
    (shatters || objEffectiveDefense after source == some ((if pay then 1 else 0) - if debuffed then 1 else 0))

#guard footwearDefense 6 false true false == some true
#guard footwearDefense 5 false true true == some true
#guard footwearDefense 6 true false false == some true

private def chooseFootwearRecovery (state : GameState) (source : ObjId)
    (past current : List Event) (accept : Bool) : Option GameState := do
  let relevant (event : Event) := match event with
    | .moved _ new .combatChain (.player player .graveyard) => player == payer &&
      (state.characteristics new).any fun card => card.types.contains .action &&
        card.subtypes.contains .attack && card.supertypes.contains (.class_ .illusionist)
    | _ => false
  if !accept || past.any relevant || !current.any relevant then some state
  else do
    let paid ← spendAssetCost state payer { resources := 1 }
    runEffect paid payer source [.prim (.gainAP .controller (.const 1))]

private def footwearRecovery (accept : Bool) : Option Bool := do
  let attack := illusionistAttack "simulation-destroyed-illusionist-attack" 4
  let block := strike "simulation-destroying-defense" 6 1
  let (withBoots, source) ← placeCard (table [footwear, attack, block]) payer .legs footwear
  let (holding, first) ← placeInHand withBoots payer attack
  let (withSpare, second) ← placeInHand holding payer attack
  let (withBlocker, defender1) ← placeInHand withSpare opponent block
  let (ready, defender2) ← placeInHand withBlocker opponent block
  let destroyAttack (s : GameState) (id guard : ObjId) : Option (GameState × List Event) := do
    let defending ← beginAttack s id
    let blocked ← runActions defending [⟨.player opponent, .defendCard guard⟩]
    let link ← activeLink blocked
    if phantasmTriggered blocked link then
      let (closed, events) := applyPhantasmClose blocked
      some ({ closed with pending := [.priority payer 0] }, events)
    else none
  let (destroyed, events1) ← destroyAttack ready first defender1
  let one ← chooseFootwearRecovery destroyed source [] events1 accept
  let (destroyedAgain, events2) ← destroyAttack one second defender2
  let two ← chooseFootwearRecovery destroyedAgain source events1 events2 true
  let offTurn ← chooseFootwearRecovery { destroyed with active := some opponent } source [] events1 true
  return (one.poolOf payer).actionPoints == (if accept then 2 else 1) &&
    (one.poolOf payer).resources == (if accept then 5 else 6) &&
    (two.poolOf payer).actionPoints + 1 == (one.poolOf payer).actionPoints &&
    (two.poolOf payer).resources == (one.poolOf payer).resources &&
    (offTurn.poolOf payer).actionPoints == (destroyed.poolOf payer).actionPoints &&
    (offTurn.poolOf payer).resources == 5

#guard footwearRecovery true == some true
#guard footwearRecovery false == some true

private def auraFixture : CardDef :=
  { id := ⟨"simulation-weapon-aura"⟩
    front := { name := "Test weapon aura", types := [.instant], subtypes := [.aura]
               supertypes := [.class_ .illusionist], keywords := [.goAgain] } }

-- MON003 and MON088 make each matching aura its own attack source.
private def auraWeaponScenario (iris yellow : Bool) : Option Bool := do
  let permanent := auraFixture
  let other := { permanent with
    id := ⟨"simulation-ordinary-aura"⟩
    front := { permanent.front with supertypes := [.generic] } }
  let supplier := if iris then FabCards.MON.MON_088 else FabCards.MON.MON_003
  let pitch : CardDef :=
    { id := ⟨"simulation-aura-pitch"⟩
      front := { name := "Test pitched card", types := [.action]
                 color := if yellow then some .yellow else some .red } }
  let cost := if iris then 3 else 0
  let power := if iris then 4 else 1
  let (holding, source) ← placeCard (table [permanent, other, supplier, pitch]) payer .weapon supplier
  let (withAura, auraId) ← placeCard holding payer .permanent permanent
  let (withSecond, secondId) ← placeCard withAura payer .permanent permanent
  let (withNonIllusion, unrelated) ← placeCard withSecond payer .permanent other
  let (withEnemy, enemy) ← placeCard withNonIllusion opponent .permanent permanent
  let (ready, _) ← placeCard withEnemy payer .pitch pitch
  let attack := fun id => (⟨.player payer, .attackWeapon id⟩ : Action)
  let defend ← runActions ready (attack auraId :: (passBoth ++ passBoth))
  let link ← activeLink defend
  let dealt ← finishDamage defend
  let resolved ← runActions dealt passBoth
  let next ← runActions resolved (attack secondId :: (passBoth ++ passBoth))
  let nextLink ← activeLink next
  let closed := (closeCombatChainStep next).1
  let offTurn := { ready with active := some opponent }
  return !canAttackWithWeapon ready payer source && canAttackWithWeapon ready payer auraId &&
    !canAttackWithWeapon ready payer unrelated && !canAttackWithWeapon ready payer enemy &&
    !canAttackWithWeapon offTurn payer auraId &&
    (offTurn.characteristics auraId).any (fun chars => !chars.types.contains .weapon) &&
    (ready.characteristics auraId).any (fun chars => chars.types.contains .weapon && chars.basePower == some power) &&
    (closed.cardDefOf? auraId).any (·.id == permanent.id) &&
    closed.locate auraId == some (.player payer .permanent) &&
    decide (ready.physIds.Perm closed.physIds) &&
    link.attackSource == some auraId && linkAttackPower defend link == power.toNat &&
    !canAttackWithWeapon resolved payer auraId && canAttackWithWeapon resolved payer secondId &&
    (resolved.poolOf payer).actionPoints == (if iris || yellow then 2 else 1) &&
    (resolved.poolOf payer).resources == 6 - cost && nextLink.attackSource == some secondId &&
    (next.poolOf payer).resources == 6 - 2 * cost

#guard auraWeaponScenario false true == some true
#guard auraWeaponScenario false false == some true
#guard auraWeaponScenario true false == some true

-- Removing Iris does not remove the attack proxy, but the aura loses the
-- power Iris supplied. Go Again belongs to the granted attack itself.
private def irisLeavesScenario : Option Bool := do
  let iris := FabCards.MON.MON_088
  let (equipped, source) ← placeCard (table [iris, auraFixture]) payer .weapon iris
  let (ready, aura) ← placeCard equipped payer .permanent auraFixture
  let defending ← runActions ready (⟨.player payer, .attackWeapon aura⟩ :: (passBoth ++ passBoth))
  let before ← activeLink defending
  let work := { defending with
    pending := .run payer source false [] [.prim (.destroy .self_)] :: defending.pending }
  let (disarmed, _) ← (advance 64 work []).toOption
  let after ← activeLink disarmed
  let dealt ← finishDamage disarmed
  let resolved ← runActions dealt passBoth
  return linkAttackPower defending before == 4 && linkAttackExists disarmed after &&
    linkAttackPower disarmed after == 0 && linkHasKeyword disarmed after .goAgain &&
    dealt.lifeOf opponent == 20 && (resolved.poolOf payer).actionPoints == 2

#guard irisLeavesScenario == some true

private def luminarisCardAttackScenario (yellow : Bool) : Option Bool := do
  let luminaris := FabCards.MON.MON_003
  let attack : CardDef :=
    { id := ⟨"simulation-luminaris-action"⟩
      front := { name := "Test Illusionist attack", types := [.action], subtypes := [.attack],
                 supertypes := [.class_ .illusionist], cost := some { actionPoints := 1 }, power := some 2 } }
  let pitch : CardDef :=
    { id := ⟨"simulation-luminaris-color"⟩
      front := { name := "Test pitch color", types := [.action], color := some (if yellow then .yellow else .red) } }
  let (equipped, _) ← placeCard (table [luminaris, attack, pitch]) payer .weapon luminaris
  let (pitched, _) ← placeCard equipped payer .pitch pitch
  let (ready, id) ← placeInHand pitched payer attack
  let defending ← runActions ready (play payer id :: (passBoth ++ passBoth))
  let link ← activeLink defending
  return linkHasKeyword defending link .goAgain == yellow

#guard luminarisCardAttackScenario true == some true
#guard luminarisCardAttackScenario false == some true

-- The weapon grant and ordinary weapon modifiers also affect physical token objects.
private def irisTokenAscensionScenario : Option Bool := do
  let iris := FabCards.MON.MON_088
  let shield := FabCards.MON.MON_104
  let ascend := FabCards.MON.MON_034_Y
  let (equipped, source) ← placeCard (table [iris, shield, ascend]) payer .weapon iris
  let (withToken, _, _) := execPrim equipped payer source [] (.createToken .controller shield.id 1)
  let [aura] ← some (withToken.zone (.player payer .permanent)) | none
  let (ready, card) ← placeInHand withToken payer ascend
  let enhanced ← runActions ready (play payer card :: passBoth)
  let defending ← runActions enhanced (⟨.player payer, .attackWeapon aura⟩ :: (passBoth ++ passBoth))
  let link ← activeLink defending
  return (withToken.obj? aura).any (·.kind == .token shield.id) &&
    (enhanced.characteristics aura).any (fun chars => chars.basePower == some 4 && chars.power == some 5) &&
    linkAttackPower defending link == 5 && linkHasKeyword defending link .goAgain

#guard irisTokenAscensionScenario == some true

private def library : CardDef := FabCards.MON.MON_000

private def yellowFixture : CardDef :=
  { id := ⟨"simulation-yellow-for-library"⟩
    front := { name := "Test yellow card", types := [.action], color := some .yellow, pitch := some 2 } }

private def castLibrary (state : GameState) : Option (GameState × ObjId) := do
  let (holding, source) ← placeInHand state payer library
  let placed ← runActions holding (play payer source :: passBoth)
  let [source] ← some (arenaLandmarks placed) | none
  if cardIn placed payer .permanent library then some (placed, source) else none

-- MON000 is a permanent Landmark. Each hero is checked independently against
-- yellow cards in pitch before the end-phase refill.
private def libraryIntellect (otherYellows : Nat) (ownerTurn : Bool) : Option Bool := do
  let previous := { library with
    id := ⟨"simulation-superseded-landmark"⟩
    front := { library.front with name := "Test older landmark" } }
  let hero : CardDef :=
    { id := ⟨"simulation-library-hero"⟩, front := { name := "Test hero", types := [.hero], intellect := some 4 } }
  let cards := [library, previous, hero, yellowFixture]
  let (older, _) ← placeCard (table cards) opponent .permanent previous
  let (firstHero, _) ← placeCard older payer .hero hero
  let (seated, _) ← placeCard firstHero opponent .hero hero
  let (resolved, source) ← castLibrary seated
  let (first, _) ← placeCard resolved payer .pitch yellowFixture
  let (funded, _) ← placeCard first payer .pitch yellowFixture
  let pitched ← (List.range otherYellows).foldlM (fun state _ =>
    (placeCard state opponent .pitch yellowFixture).map Prod.fst) funded
  let ready ← pitched.turnOrder.foldlM (fun state player =>
    (List.range 5).foldlM (fun state _ =>
      (placeCard state player .deck yellowFixture).map Prod.fst) state) pitched
  let endPlayer := if ownerTurn then payer else opponent
  let opening ← ((advance 64 { ready with active := some endPlayer, pending := [.endPhaseStart endPlayer] } []).toOption).map Prod.fst
  let [trigger] ← some opening.pendingTriggers | none
  let endPhase ← runActions opening [⟨.player endPlayer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  let pitchReturn := ready.turnOrder.flatMap fun player =>
    (ready.zone (.player player .pitch)).map fun id => Action.mk (.player player) (.pitchReturnPick id)
  let cleaned ← runActions endPhase pitchReturn
  return decide (LegendaryLimitOk ⟨cards⟩ [library.id]) && !decide (LegendaryLimitOk ⟨cards⟩ [library.id, library.id]) &&
    library.front.pitch.isNone && (resolved.poolOf payer).resources == 4 &&
    cardIn resolved opponent .graveyard previous && arenaLandmarks resolved == [source] && trigger.source == source &&
    ready.intellectOf payer == 4 && endPhase.intellectOf payer == 5 && endPhase.refillCount payer == 5 &&
    endPhase.intellectOf opponent == (if otherYellows >= 2 then 5 else 4) &&
    cleaned.intellectOf payer == 4 &&
    (cleaned.zone (.player endPlayer .hand)).length == (if ownerTurn || otherYellows >= 2 then 5 else 4)

#guard [true, false].all fun ownTurn =>
  [1, 2].all fun yellows => libraryIntellect yellows ownTurn == some true

private def libraryDestruction : Option Bool := do
  let red := { yellowFixture with
    id := ⟨"simulation-red-for-library"⟩, front := { yellowFixture.front with color := some .red } }
  let (placed, source) ← castLibrary (table [library, yellowFixture, red])
  let (oneYellow, one) ← placeInHand placed opponent yellowFixture
  let (first, wrong) ← placeInHand oneYellow opponent red
  let (ready, two) ← placeInHand first opponent yellowFixture
  let takeTurn (state : GameState) :=
    { state.setPool opponent { actionPoints := 1 } with active := some opponent, pending := [.priority opponent 0] }
  let turn := takeTurn ready
  let activate : Action := ⟨.player opponent, .activateAbility source 1 none⟩
  let pick (target : Option ObjId) : Action := ⟨.player opponent, .pickShuffleCard target⟩
  let selecting ← runActions turn [activate]
  let selectedOne ← runActions selecting [pick (some one)]
  let selectedBoth ← runActions selectedOne [pick (some two)]
  let paid ← runActions selectedBoth [pick none]
  let ended ← runActions paid passBoth.reverse
  return (runActions (takeTurn first) [activate]).isNone &&
    (runActions selecting [pick (some wrong)]).isNone && (runActions selectedOne [pick none]).isNone &&
    (runActions selectedOne [pick (some one)]).isNone && (selectedBoth.zone (.player opponent .graveyard)).isEmpty &&
    (paid.zone (.player opponent .graveyard)).length == 2 && arenaLandmarks paid == [source] &&
    (paid.poolOf opponent).actionPoints == 0 && (ended.poolOf opponent).actionPoints == 1 &&
    (arenaLandmarks ended).isEmpty && cardIn ended payer .graveyard library

#guard libraryDestruction == some true

end FabTest.MonLightEquipmentSimulations
