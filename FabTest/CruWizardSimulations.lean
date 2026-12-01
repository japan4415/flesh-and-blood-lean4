module

import FabTest.CruSimulationFixtures
import FabCards.CRU
meta import FabTest.CruSimulationFixtures
meta import FabCards.CRU

/-! # Crucible of War Wizard rule simulations -/

namespace FabTest.CruWizardSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.CRU

private def wizardAction : CardFilter :=
  { supertypes := [.class_ .wizard], types := [.action], excludeSubtypes := [.attack] }

private def wizardBoard (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((start.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 6 }

private def spell (name : String) (kind : CardType) (cost : Nat) (body : Effect)
    (goAgain : Bool := false) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [kind], supertypes := [.class_ .wizard]
               cost := some { resources := cost, actionPoints := if kind == .action then 1 else 0 }
               keywords := if goAgain then [.goAgain] else [], playEffect := some { body } } }

-- CRU160 uses a paid, once-per-turn action with a hero target, independent
-- of the weapon-attack path (CR 5.2, 8.5.3).
private def staffDamageScenario (target : PlayerId) : Option Bool := do
  let staff : CardDef :=
    { id := ⟨"simulation-arcane-action-staff"⟩
      front := { name := "Test staff", types := [.weapon], subtypes := [.staff, .twoHanded]
                 abilities := [.activated .action true { actionPoints := 1, resources := 2 }
                   [] none false { body := .nop }] } }
  let (ready, id) ← placeCard (wizardBoard [staff]) payer .weapon staff
  let use : Action := ⟨.player payer, .activateAbility id 0 none⟩
  let settled ← runActions ready (use :: passBoth)
  let shielded := (execPrim settled target id [] (.preventDamageOnce .controller (.const 1))).1
  let (hit, events) := applyDamageWithPrevention shielded target .arcane 2 (some (payer, id))
  let rearmed := hit.setPool payer { actionPoints := 1, resources := 2 }
  return (hit.poolOf payer).resources == 4 && (hit.poolOf payer).actionPoints == 0 &&
    events.contains (.damageDealt target .arcane 1) && hit.lifeOf target == 29 &&
    hit.lifeOf (if target == payer then opponent else payer) == 30 &&
    !(canAttackWithWeapon ready payer id) && !(legalActions rearmed).contains use &&
    (runActions (ready.setPool payer { actionPoints := 1, resources := 1 }) [use]).isNone

#guard staffDamageScenario payer == some true
#guard staffDamageScenario opponent == some true

-- CRU161 responds to a card with an arcane effect. Each payment applies to
-- its own stack object and marks the equipment for the next end phase (CR 4.4, 5.1, 6.6).
private def payForArcaneCard (state : GameState) (gear layer : ObjId) (accept : Bool) :
    Option (GameState × Option Nat) := do
  let card ← state.cardDefOf? layer
  let alreadyApplied := state.activeEffects.any fun effect =>
    effect.source == gear && effect.target == .obj layer && effect.op == .addArcaneDamageFromSource 1
  if !accept || !(state.zone .stack).contains layer ||
      !cardAnnouncedArcaneDamage card none || alreadyApplied ||
      !(state.zone (.player payer .arms)).contains gear then return (state, none)
  else
    let paid ← spendAssetCost state payer { resources := 1 }
    let id := paid.nextTimestamp
    let effect : ContinuousEffect :=
      { id, source := gear, controller := payer, target := .obj layer
        op := .addArcaneDamageFromSource 1, timestamp := ⟨id⟩, duration := .thisTurn }
    return ({ paid with activeEffects := effect :: paid.activeEffects, nextTimestamp := id + 1 },
      some state.turn)

private def arcaneEquipmentScenario : Option Bool := do
  let gear : CardDef :=
    { id := ⟨"simulation-arcane-cast-equipment"⟩
      front := { name := "Test arcane equipment", types := [.equipment], subtypes := [.arms]
                 defense := some 0, keywords := [.arcaneBarrier 1] } }
  let attack := spell "Test arcane effect" .instant 0 (.prim (.dealDamage .arcane .opposingHero (.const 2)))
  let ordinary := spell "Test ordinary effect" .instant 0 (.prim (.gainLife .controller (.const 1)))
  let (withGear, gearId) ← placeCard (wizardBoard [gear, attack, ordinary]) payer .arms gear
  let (withDamage, id) ← placeInHand withGear payer attack
  let (withSecond, second) ← placeInHand withDamage payer attack
  let (ready, ordinaryId) ← placeInHand withSecond payer ordinary
  let first ← runActions ready [⟨.player payer, .playCard id⟩]
  let layer ← (first.zone .stack).head?
  let (declined, noMark) ← payForArcaneCard first gearId layer false
  let declineDamage ← runActions declined passBoth
  let (paid, mark) ← payForArcaneCard first gearId layer true
  let (sameCard, repeatedMark) ← payForArcaneCard paid gearId layer true
  let shielded := (execPrim sameCard opponent layer [] (.preventDamageOnce .controller (.const 1))).1
  let firstDamage ← runActions shielded passBoth
  let next ← runActions firstDamage [⟨.player payer, .playCard second⟩]
  let nextLayer ← (next.zone .stack).head?
  let (paidAgain, anotherMark) ← payForArcaneCard next gearId nextLayer true
  let damage ← runActions paidAgain passBoth
  let waiting ← runActions damage [⟨.player payer, .playCard ordinaryId⟩]
  let plainLayer ← (waiting.zone .stack).head?
  let (plain, failed) ← payForArcaneCard waiting gearId plainLayer true
  let finished ← runActions plain passBoth
  let endPhase := beginEndPhase { finished with active := some opponent } opponent []
  let destroyed := if mark == some endPhase.turn then (destroyManyObjs endPhase [gearId]).1
    else endPhase
  return noMark.isNone && failed.isNone && repeatedMark.isNone && mark == anotherMark &&
    declineDamage.lifeOf opponent == 28 && firstDamage.lifeOf opponent == 28 &&
    damage.lifeOf opponent == 25 && (finished.poolOf payer).resources == 4 &&
    (finished.zone (.player payer .arms)).contains gearId &&
    (arcaneBarrierEffects finished payer).any (·.action == .arcaneBarrierPrevent 1) &&
    (destroyed.zone (.player payer .arms)).isEmpty &&
    (arcaneBarrierEffects destroyed payer).isEmpty

#guard arcaneEquipmentScenario == some true

-- CRU162 gives one filtered timing permission. Its arcane clause checks
-- paid plays of other Wizard actions on the same turn
-- (CR 5.1, 6.7, 8.5.3).
private def chainArcaneScenario (previousWizard : Bool) : Option Bool := do
  let next := spell "Test next Wizard non-attack" .action 0 .nop
  let setup := spell "Test preceding Wizard action" .action 0 .nop true
  let regular := spell "Test unrelated action" .action 0 .nop true
  let unrelated := { regular with front := { regular.front with supertypes := [.generic] } }
  let chain := CRU_162_Y
  let initial := (wizardBoard [next, setup, unrelated, chain]).setPool payer
    { actionPoints := 2, resources := 6 }
  let prior := if previousWizard then setup else unrelated
  let (withPrior, priorId) ← placeInHand initial payer prior
  let (withChain, chainId) ← placeInHand withPrior payer chain
  let (withOrdinary, ordinaryId) ← placeInHand withChain payer unrelated
  let (withWizard, nextId) ← placeInHand withOrdinary payer next
  let (ready, finalId) ← placeInHand withWizard payer next
  let earlier ← runActions ready (⟨.player payer, .playCard priorId⟩ :: passBoth)
  let damage ← runActions earlier (⟨.player payer, .playCard chainId⟩ :: passBoth)
  let bypass ← runActions damage (⟨.player payer, .playCard ordinaryId⟩ :: passBoth)
  let permitted ← runActions bypass (⟨.player payer, .playCard nextId true⟩ :: passBoth)
  return damage.activeEffects.length == 1 && damage.lifeOf opponent == (if previousWizard then 27 else 30) &&
    !(canPlayCard damage payer ordinaryId true) && canPlayCard bypass payer nextId true &&
    !(canPlayCard permitted payer finalId true) && permitted.activeEffects.isEmpty &&
    (permitted.poolOf payer).actionPoints == 1 && (permitted.poolOf payer).resources == 5

#guard chainArcaneScenario true == some true
#guard chainArcaneScenario false == some true

private def arcaneAgainstTwoOpponents : Option Bool := do
  let third : PlayerId := ⟨2⟩
  let preceding := spell "Test earlier Wizard card" .action 0 .nop true
  let pulse := CRU_162_Y
  let initial := wizardBoard [preceding, pulse]
  let config : GameConfig := { format := .upf, mode := .upf 3, ruleSet := .coreOnly }
  let initial := { initial with config, turnOrder := [payer, opponent, third] }
  let (withPrior, priorId) ← placeInHand (initial.setLife third 30) payer preceding
  let (ready, id) ← placeInHand withPrior payer pulse
  let passes : List Action := [⟨.player payer, .pass⟩, ⟨.player opponent, .pass⟩, ⟨.player third, .pass⟩]
  let prior ← runActions ready (⟨.player payer, .playCard priorId⟩ :: passes)
  let shielded := (execPrim prior opponent id [] (.preventDamageOnce .controller (.const 2))).1
  let resolved ← runActions shielded (⟨.player payer, .playCard id⟩ :: passes)
  return resolved.lifeOf payer == 30 && resolved.lifeOf opponent == 29 &&
    resolved.lifeOf third == 27

#guard arcaneAgainstTwoOpponents == some true

-- CRU163 completes Opt before moving the resolving card into its owner's
-- hand when the earlier Wizard action qualifies (CR 3.7, 5.3, 8.5.22).
private def optAndReturnScenario (previousWizard : Bool) : Option Bool := do
  let other := spell "Test earlier Wizard action" .action 0 .nop true
  let nonWizard := { other with
    id := ⟨"simulation-before-opt-nonwizard"⟩
    front := { other.front with name := "Test earlier generic action", supertypes := [.generic] } }
  let earlier := if previousWizard then other else nonWizard
  let scry := CRU_163_B
  let initial := wizardBoard [earlier, scry]
  let (withDeck, bottom) ← placeCard initial payer .deck earlier
  let (withTop, top) ← placeCard withDeck payer .deck earlier
  let (hand, starter) ← placeInHand withTop payer earlier
  let prior ← runActions hand (⟨.player payer, .playCard starter⟩ :: passBoth)
  let (ready, id) ← placeInHand prior payer scry
  let selecting ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let resolved ← runActions selecting [⟨.player payer, .optPick false⟩, ⟨.player payer, .optPick true⟩]
  let contains (zone : ZoneKind) := (resolved.zone (.player payer zone)).any fun id =>
    (resolved.cardDefOf? id).any (·.id == scry.id)
  return resolved.zone (.player payer .deck) == [bottom, top] && contains .hand == previousWizard &&
    contains .graveyard == !previousWizard && (resolved.poolOf payer).actionPoints == 0

#guard optAndReturnScenario true == some true
#guard optAndReturnScenario false == some true

-- CRU164 permits a cheap instant card on the stack and removes that exact
-- object before any of its resolution instructions (CR 5.1, 5.3, 8.5).
private def negateScenario (cost : Nat) (usesX : Bool := false) : Option Bool := do
  let base := spell "Test instant target" .instant (if usesX then 0 else cost)
    (.prim (.gainLife .controller (.const 3)))
  let target := { base with front := { base.front with xCostFactor := if usesX then 1 else 0 } }
  let cancel := CRU_164_B
  let initial := (wizardBoard [target, cancel]).setPool opponent { resources := 2 }
  let current := { initial with pending := [.priority opponent 0] }
  let (withCounter, cancelId) ← placeInHand current payer cancel
  let (ready, targetId) ← placeInHand withCounter opponent target
  let declaration : List Action := if usesX then
    [⟨.player opponent, .pickVariableResources (some cost)⟩] else []
  let announced ← runActions ready
    (⟨.player opponent, .playCard targetId⟩ :: declaration ++ [⟨.player opponent, .pass⟩])
  let layer ← (announced.zone .stack).head?
  let uncanceled ← runActions announced [⟨.player payer, .pass⟩]
  let cast : Action := ⟨.player payer, .playCard cancelId⟩
  if cost > 1 then
    return !(legalActions announced).contains cast && (runActions announced [cast]).isNone &&
      uncanceled.lifeOf opponent == 33
  else
    let choose ← runActions announced [cast]
    let pick : Action := ⟨.player payer, .pickObjectTarget layer⟩
    let finished ← runActions choose (pick :: passBoth)
    return !canPlayCard ready payer cancelId && (legalActions choose).contains pick &&
      (uncanceled.lifeOf opponent == 33) && finished.lifeOf opponent == 30 &&
      (finished.zone .stack).isEmpty && (finished.poolOf payer).resources == 5 &&
      (finished.layerMeta.get? layer.n).isNone &&
      ((finished.zone (.player opponent .graveyard)).any fun id =>
        (finished.cardDefOf? id).any (·.id == target.id))

#guard negateScenario 0 == some true
#guard negateScenario 1 == some true
#guard negateScenario 2 == some true
#guard negateScenario 1 true == some true
#guard negateScenario 2 true == some true

private def negateNonInstantScenario : Option Bool := do
  let target := spell "Test action played at instant timing" .action 0 .nop
  let (withCounter, counterId) ← placeInHand (wizardBoard [target, CRU_164_B]) payer CRU_164_B
  let (ready, id) ← placeInHand withCounter payer target
  let allowed := applyChainLinkMod ready payer id [] (.player .controller)
    (.nextCardAsInstant wizardAction) .thisTurn
  let announced ← runActions allowed [⟨.player payer, .playCard id true⟩]
  return !canPlayCard announced payer counterId

#guard negateNonInstantScenario == some true

private def arcaneSpell (name : String) (cost damage : Nat) (after : Effect := .nop) : CardDef :=
  let base := spell name .action cost .nop
  let effect : EffectDef :=
    { targets := [{ kind := .hero }]
      body := .seqL [.prim (.dealDamage .arcane (.ownerOfSlot 0) (.const damage)), after] }
  { base with front := { base.front with playEffect := some effect } }

private def castAtHero (state : GameState) (card : ObjId) (target : PlayerId)
    (asInstant : Bool := false) : Option GameState :=
  runActions state ([⟨.player payer, .playCard card asInstant⟩,
    ⟨.player payer, .pickHeroTarget target⟩] ++ passBoth)

private def nextArcaneBonus : Effect :=
  .grant (.player .controller) (.addToNextArcaneCard (.const 1)) .thisTurn

private def permitInstantTiming (state : GameState) (source : ObjId) (card : CardDef) :
    GameState :=
  applyChainLinkMod state payer source [] (.player .controller)
    (.nextCardAsInstant { nameIn := [card.front.name] }) .thisTurn

-- CRU165–CRU167 can be played at instant speed on the other player's turn.
-- Opt size changes by strip, and the boost is spent only on a qualifying card
-- (CR 5.1, 6.4, 8.5.22).
private def foresightScenario (setup : CardDef) (count : Nat) : Option Bool := do
  let ordinary := spell "Test ordinary instant" .instant 0 .nop
  let strike := spell "Test arcane instant" .instant 0
    (.prim (.dealDamage .arcane .opposingHero (.const 2)))
  let initial := wizardBoard [setup, ordinary, strike]
  let (withSetup, id) ← placeInHand initial payer setup
  let (withOrdinary, other) ← placeInHand withSetup payer ordinary
  let (holding, first) ← placeInHand withOrdinary payer strike
  let (withAttacks, second) ← placeInHand holding payer strike
  let stocked ← (List.range 4).foldlM (fun state _ =>
    (placeCard state payer .deck ordinary).map Prod.fst) withAttacks
  let otherTurn := { stocked.setPool payer { resources := 6 } with active := some opponent }
  let play : Action := ⟨.player payer, .playCard id true⟩
  let choosing ← runActions otherTurn (play :: passBoth)
  let choice : Action := ⟨.player payer, .optPick false⟩
  let checked := (List.range count).map (fun _ => choice)
  let resolved ← runActions choosing checked
  let afterOtherPass (state : GameState) (card : ObjId) := runActions state
    ([⟨.player opponent, .pass⟩, ⟨.player payer, .playCard card⟩] ++ passBoth)
  let ordinaryResolved ← afterOtherPass resolved other
  let damaged ← afterOtherPass ordinaryResolved first
  let next ← afterOtherPass damaged second
  let noCarry ← afterOtherPass (ordinaryResolved.expireEffects .thisTurn) first
  let deck := Zone.player payer .deck
  return (legalActions otherTurn).contains play && !canPlayCard stocked payer id true &&
    canPlayCard stocked payer id && !canPlayCard otherTurn payer id &&
    (stocked.zone deck).drop count ++ (stocked.zone deck).take count == resolved.zone deck &&
    !(legalActions resolved).contains choice &&
    ordinaryResolved.activeEffects.length == 1 && damaged.lifeOf opponent == 27 &&
    next.lifeOf opponent == 25 && noCarry.lifeOf opponent == 28 &&
    (next.poolOf payer).actionPoints == 0 && (next.poolOf payer).resources == 6

#guard foresightScenario CRU_165_R 3 == some true
#guard foresightScenario CRU_166_Y 2 == some true
#guard foresightScenario CRU_167_B 1 == some true

-- CRU168–CRU170 settle the selected hero's arcane damage, including
-- prevention, before asking for the Opt choice (CR 6.4, 8.5.3, 8.5.22).
private def damageBeforeOptScenario (damage : Nat) (target : PlayerId) : Option Bool := do
  let card := arcaneSpell "Test arcane damage then Opt" 1 damage (.prim (.opt .controller 1))
  let initial := wizardBoard [card]
  let (deck, bottom) ← placeCard initial payer .deck card
  let (withTop, top) ← placeCard deck payer .deck card
  let (ready, id) ← placeInHand withTop payer card
  let prepared := (execPrim ready target id [] (.preventDamageOnce .controller (.const 1))).1
  let choosing ← castAtHero prepared id target
  let opt : Action := ⟨.player payer, .optPick false⟩
  let resolved ← runActions choosing [opt]
  return choosing.lifeOf target == 30 - Int.ofNat (damage - 1) &&
    choosing.lifeOf (if target == payer then opponent else payer) == 30 &&
    (legalActions choosing).contains opt && resolved.lifeOf target == choosing.lifeOf target &&
    resolved.zone (.player payer .deck) == [bottom, top] &&
    (resolved.poolOf payer).resources == 5

#guard damageBeforeOptScenario 3 opponent == some true
#guard damageBeforeOptScenario 2 payer == some true
#guard damageBeforeOptScenario 1 opponent == some true

-- CRU171–CRU173 do their own damage before creating a one-card modifier
-- for the next arcane-damage effect (CR 6.4, 6.7, 8.5.3).
private def subsequentDamageScenario (damage : Nat) : Option Bool := do
  let card := arcaneSpell "Test damage plus next damage" 2 damage nextArcaneBonus
  let instant := spell "Test follow-up arcane effect" .instant 0
    (.prim (.dealDamage .arcane .opposingHero (.const 2)))
  let ordinary := spell "Test non-arcane instant" .instant 0 .nop
  let (set, id) ← placeInHand (wizardBoard [card, instant, ordinary]) payer card
  let (withOrdinary, other) ← placeInHand set payer ordinary
  let (holding, first) ← placeInHand withOrdinary payer instant
  let (ready, second) ← placeInHand holding payer instant
  let resolved ← castAtHero ready id opponent
  let noUse ← runActions resolved (⟨.player payer, .playCard other⟩ :: passBoth)
  let firstHit ← runActions noUse (⟨.player payer, .playCard first⟩ :: passBoth)
  let last ← runActions firstHit (⟨.player payer, .playCard second⟩ :: passBoth)
  return resolved.lifeOf opponent == 30 - Int.ofNat damage &&
    noUse.lifeOf opponent == resolved.lifeOf opponent && noUse.activeEffects.length == 1 &&
    firstHit.lifeOf opponent == resolved.lifeOf opponent - 3 &&
    last.lifeOf opponent == firstHit.lifeOf opponent - 2 &&
    (last.poolOf payer).resources == 4

#guard subsequentDamageScenario 4 == some true
#guard subsequentDamageScenario 3 == some true
#guard subsequentDamageScenario 2 == some true

-- CRU174–CRU176 allow instant timing after another Wizard non-attack action
-- has actually been played this turn (CR 5.1, 8.5.3).
private def actionTimingScenario (card : CardDef) (damage : Nat)
    (earlier : CardDef) (qualifies : Bool) : Option Bool := do
  let initial := wizardBoard [card, earlier]
  let (withCard, id) ← placeInHand initial payer card
  let (ready, otherId) ← placeInHand withCard payer earlier
  let ordinary ← castAtHero ready id opponent
  let offTurn := { ready.setPool payer { resources := 6 } with active := some opponent }
  let permitted := permitInstantTiming offTurn otherId earlier
  let previously ← runActions permitted
    (⟨.player payer, .playCard otherId (earlier.front.hasType .action)⟩ :: passBoth)
  let checked := !canPlayCard offTurn payer id true &&
    canPlayCard previously payer id true == qualifies &&
    !canPlayCard { previously with nonAttackActionSupertypesThisTurn := [] } payer id true &&
    ordinary.lifeOf opponent == 30 - Int.ofNat damage && (ordinary.poolOf payer).actionPoints == 0
  if !qualifies then return checked
  else
    let offered ← runActions previously [⟨.player opponent, .pass⟩]
    let cast ← castAtHero offered id opponent true
    return checked && cast.lifeOf opponent == 30 - Int.ofNat damage &&
      (cast.poolOf payer).actionPoints == 0 && (cast.poolOf payer).resources == 5

private def priorWizardAction := spell "Test other Wizard action" .action 0 .nop
private def priorWizardInstant := spell "Test other Wizard instant" .instant 0 .nop
private def priorGenericAction :=
  { priorWizardAction with front := { priorWizardAction.front with supertypes := [.generic] } }

#guard actionTimingScenario CRU_174_R 3 priorWizardAction true == some true
#guard actionTimingScenario CRU_175_Y 2 priorWizardAction true == some true
#guard actionTimingScenario CRU_176_B 1 priorWizardAction true == some true
#guard actionTimingScenario CRU_174_R 3 priorGenericAction false == some true
#guard actionTimingScenario CRU_174_R 3 priorWizardInstant false == some true

end FabTest.CruWizardSimulations
