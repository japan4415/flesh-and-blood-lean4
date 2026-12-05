module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures
import Fab.Rules.Deck
meta import Fab.Rules.Deck
import FabCards.MON
meta import FabCards.MON

/-! # Rules introduced only in the Monarch launch decks -/

namespace FabTest.MonLaunchDeckSimulations

open Fab FabTest.CruSimulationFixtures FabCards.MON

private def table (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := { GameConfig.ccDuel with format := .blitz }, cards := ⟨cards⟩
      turn := 3, active := some payer, turnOrder := [payer, opponent], phase := .actionPhase
      pending := [.priority payer 0] }
  ((initial.setLife payer 20).setLife opponent 20).setPool payer { resources := 4, actionPoints := 2 }

private def runEffect (state : GameState) (id : ObjId) (effects : List Effect) : Option (GameState × List Event) :=
  (advance 64 { state with pending := .run payer id false [] effects :: state.pending } []).toOption

private def lesson : CounterKind := .named "lesson"

private def readyMentor (state : GameState) (mentor : CardDef) (count : Nat) (reveal : Bool) :
    Option (GameState × ObjId) := do
  let (staged, id) ← placeCard state payer .arsenal mentor
  let hidden := updateSingleObject staged id (fun o => { (o.addCounterVal lesson count) with faceDown := true })
  let start (player : PlayerId) := (advance 64
    { hidden with active := some player, pending := .startPhaseWork player :: hidden.pending } []).toOption
  let (offTurn, _) ← start opponent
  let (ownTurn, _) ← start payer
  let [trigger] ← some ownTurn.pendingTriggers | none
  if !offTurn.pendingTriggers.isEmpty || trigger.source != id || trigger.sourceLki.cardId.isSome then none else do
  let offered ← runActions ownTurn
    [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  let (turned, events) ← (step 64 offered ⟨.player payer, .pickMay reveal⟩).toOption
  if (turned.obj? id).any (fun o => o.faceDown == !reveal) &&
      events.contains (.madePublic payer id mentor.id) == reveal then
    some ({ turned with phase := .actionPhase }, id)
  else none

private def mentorDeckScenario (mentor : CardDef) (klass : ClassType) : Bool :=
  let hero (className : ClassType) (young : Bool) : CardDef :=
    { id := ⟨"simulation-mentor-hero"⟩
      front := { name := "Test hero", types := [.hero], supertypes := [.class_ className]
                 subtypes := if young then [.young] else [], life := some (if young then 20 else 40) } }
  let allowed (chosen : CardDef) := decide (CardAllowedForHero ⟨[mentor]⟩ chosen mentor.id)
  allowed (hero klass true) && !allowed (hero klass false) && !allowed (hero .guardian true)

#guard ([(BOL_002, .warrior), (CHN_002, .runeblade), (LEV_002, .brute), (PSM_002, .illusionist)] :
  List (CardDef × ClassType)).all fun (mentor, klass) => mentorDeckScenario mentor klass

private def prize : CardDef :=
  { id := ⟨"simulation-mentor-specific-deck-card"⟩
    front := { name := "Test specialization reward", types := [.action], keywords := [.specialization "Test Hero"] } }

private def filler : CardDef :=
  { id := ⟨"simulation-mentor-ordinary-deck-card"⟩
    front := { name := "Test ordinary deck card", types := [.action] } }

private def placeReward (state : GameState) :
    Option (GameState × ObjId × ObjId) := do
  let (withFiller, neutral) ← placeCard state payer .deck filler
  let (ready, objective) ← placeCard withFiller payer .deck prize
  return (ready, objective, neutral)

private def faceUp (state : GameState) (id : ObjId) : Bool :=
  state.locate id == some (.player payer .arsenal) && (state.obj? id).any (fun o => !o.faceDown)

private def countLesson (state : GameState) (id : ObjId) : Nat :=
  (state.obj? id).map (·.counterCount lesson) |>.getD 0

private def finishMentorSearch (state : GameState) (objective neutral : ObjId)
    (take : Bool := true) : Option GameState := do
  let choose (card : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard card⟩
  let options := legalActions state
  if options.contains (choose (some neutral)) || !(options.contains (choose (some objective))) then none else do
  let shuffling ← runActions state (if take then [choose (some objective), choose none] else [choose none])
  runActions shuffling [⟨.chance, .shuffleOrder (shuffling.zone (.player payer .deck)).reverse⟩]

private def graduated (state : GameState) (source : ObjId) : Bool :=
  (state.locate source).isNone &&
    (state.zone (.player payer .banished)).any (fun id =>
      (state.objectFace? id).any (·.types.contains .mentor)) &&
    (state.zone (.player payer .arsenal)).any (fun id =>
      faceUp state id && (state.cardDefOf? id).any (·.id == prize.id))

-- BOL002 applies a bonus to one-handed weapons. Positive hits from either
-- weapon size supply lessons, and reaching the third swaps the mentor out.
private def minervaScenario (oneHand reveal hit : Bool) (earlier : Nat)
    (take : Bool := true) : Option Bool := do
  let mentor := BOL_002
  let weapon : CardDef :=
    { id := ⟨"simulation-mentor-weapon"⟩
      front := { name := "Test mentored weapon", types := [.weapon], power := some 2
                 subtypes := [.sword, if oneHand then .oneHanded else .twoHanded]
                 abilities := [.activated .action true {} [] none false { body := .prim .weaponAttack }] } }
  let wall : CardDef :=
    { id := ⟨"simulation-mentor-wall"⟩
      front := { name := "Test weapon defender", types := [.action], defense := some 4 } }
  let (ready, objective, neutral) ← placeReward (table [mentor, weapon, wall, prize, filler])
  let (withMentor, source) ← readyMentor ready mentor earlier reveal
  let (withWeapon, blade) ← placeCard withMentor payer .weapon weapon
  let (holding, block) ← placeInHand withWeapon opponent wall
  let defending ← runActions holding (⟨.player payer, .attackWeapon blade⟩ :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let guarded ← if hit then some defending else runActions defending [⟨.player opponent, .defendCard block⟩]
  let dealt ← runActions guarded (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let actual ← dealt.combat.bind CombatChain.activeLink?
  let advancement := reveal && hit
  let done := advancement && earlier + 1 ≥ 3
  let credited ← if advancement then resolveSingleTrigger dealt else some dealt
  let moved ← if done then finishMentorSearch credited objective neutral take else some credited
  return linkAttackPower defending link == (if reveal && oneHand then 3 else 2) &&
    actual.hit == hit && dealt.pendingTriggers.length == (if advancement then 1 else 0) &&
    graduated moved source == (done && take) && (moved.locate source).isNone == done &&
    (take || !done || ((moved.zone (.player payer .arsenal)).isEmpty &&
      (moved.zone (.player payer .deck)).contains objective)) &&
    objEffectivePower moved blade == some (if reveal && oneHand && !done then 3 else 2) &&
    (done || countLesson moved source == earlier + if advancement then 1 else 0)

#guard [true, false].all fun size => [true, false].all fun face => [true, false].all fun hit =>
  [0, 2].all fun lessons => minervaScenario size face hit lessons == some true

#guard minervaScenario true true true 2 false == some true

private def basicAction (attack : Bool) : CardDef :=
  { id := ⟨"simulation-mentor-observed-action"⟩
    front := { name := "Test observed action", types := [.action], subtypes := if attack then [.attack] else []
               power := if attack then some 3 else none, cost := some { actionPoints := 1 } } }

private def chooseDamageOrder (state : GameState) : Nat → Option GameState
  | 0 => none
  | fuel + 1 => do
    match state.pending with
    | .chooseDamageOrder chooser _ _ targets .arcane :: _ =>
      let (first, _) ← targets.head?
      let chosen ← runActions state [⟨.player chooser, .pickHeroTarget first⟩]
      chooseDamageOrder chosen fuel
    | _ => some state

-- CHN002 counts damage actually dealt to both heroes after prevention.
private def sutcliffeScenario (attack reveal shieldSelf shieldRival : Bool)
    (multiplayer : Bool := false) : Option Bool := do
  let mentor := CHN_002
  let card := basicAction attack
  let duel := table [mentor, card, prize, filler]
  let initial := if multiplayer then
      { (duel.setLife ⟨2⟩ 20).setLife ⟨3⟩ 20 with
        config := { format := .upf, mode := .upf 4, ruleSet := .coreOnly }
        turnOrder := [payer, opponent, ⟨2⟩, ⟨3⟩] }
    else duel
  let (ready, objective, neutral) ← placeReward initial
  let (withMentor, source) ← readyMentor ready mentor 1 reveal
  let (holding, id) ← placeInHand withMentor payer card
  let protect (acc : GameState) (player : PlayerId) :=
    (execPrim acc player source [] (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane))).1
  let ownShield := if shieldSelf then protect holding payer else holding
  let defended := if shieldRival then protect ownShield opponent else ownShield
  let paid ← runActions defended [⟨.player payer, .playCard id⟩]
  let applies := reveal && !attack
  let resolving ← if applies then do
    let [trigger] ← some paid.pendingTriggers | none
    runActions paid ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++
      paid.turnOrder.map (fun player => ⟨.player player, .pass⟩))
    else some paid
  let pinged ← chooseDamageOrder resolving 8
  let amount := pinged.arcaneDamageFrom source
  let gained : Nat := (if applies && !shieldSelf then 1 else 0) +
    (if applies && !shieldRival then 1 else 0) + (if applies && multiplayer then 2 else 0)
  let finished := gained ≥ 2
  let result ← if finished then finishMentorSearch pinged objective neutral else some pinged
  return paid.pendingTriggers.length == (if applies then 1 else 0) && amount == gained &&
    result.lifeOf payer == (if applies && !shieldSelf then 19 else 20) &&
    result.lifeOf opponent == (if applies && !shieldRival then 19 else 20) &&
    graduated result source == finished &&
    (!multiplayer || ([⟨2⟩, ⟨3⟩] : List PlayerId).all (fun p => result.lifeOf p == if applies then 19 else 20)) &&
    (finished || countLesson result source == 1 + gained)

#guard [true, false].all fun attack => [true, false].all fun face =>
  [true, false].all fun us => [true, false].all fun them => sutcliffeScenario attack face us them == some true
#guard sutcliffeScenario false true true true true == some true

private def sutcliffeRepeatedScenario : Option Bool := do
  let card := basicAction false
  let (ready, source) ← readyMentor (table [CHN_002, card]) CHN_002 0 true
  let playProtected (state : GameState) : Option GameState := do
    let (hand, id) ← placeInHand state payer card
    let shielded := (execPrim hand opponent source []
      (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane))).1
    let paid ← runActions shielded [⟨.player payer, .playCard id⟩]
    let resolved ← resolveSingleTrigger paid
    runActions resolved passBoth
  let first ← playProtected ready
  let second ← playProtected first
  return countLesson first source == 1 && countLesson second source == 2 &&
    second.arcaneDamageFrom source == 2 && second.lifeOf opponent == 20 && second.lifeOf payer == 18

#guard sutcliffeRepeatedScenario == some true

-- LEV002 uses the card actually banished from the deck to modify the paid
-- attack and add a lesson. Low-power cards still leave the deck.
private def barthimontScenario (high reveal : Bool) : Option Bool := do
  let mentor := LEV_002
  let attack := basicAction true
  let offering : CardDef :=
    { id := ⟨"simulation-mentor-discovery"⟩
      front := { name := "Test banishment offering", types := [.action], power := some (if high then 6 else 5) } }
  let (ready, objective, neutral) ← placeReward (table [mentor, attack, offering, prize, filler])
  let (withDeck, candidate) ← placeCard ready payer .deck offering
  let (withMentor, source) ← readyMentor withDeck mentor 1 reveal
  let (holding, id) ← placeInHand withMentor payer attack
  let paid ← runActions holding [⟨.player payer, .playCard id⟩]
  let banished ← if reveal then resolveSingleTrigger paid else some paid
  let qualified := reveal && high
  let awarded ← if qualified then finishMentorSearch banished objective neutral else some banished
  let defending ← runActions awarded (passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  return paid.pendingTriggers.length == (if reveal then 1 else 0) &&
    (banished.locate candidate).isNone == reveal &&
    (banished.zone (.player payer .banished)).any (fun card =>
      (banished.cardDefOf? card).any (·.id == offering.id)) == reveal &&
    linkHasKeyword defending link .dominate == qualified &&
    graduated defending source == qualified && (qualified || countLesson defending source == 1)

#guard [true, false].all fun high => [true, false].all fun face => barthimontScenario high face == some true

-- PSM002 counts only the named token and records its use when the trigger
-- is queued. A later token in the same turn cannot draw another card.
private def librarianScenario (earlier : Nat) (rightToken reveal : Bool) : Option Bool := do
  let mentor := PSM_002
  let shield := MON_104
  let another := { shield with id := ⟨"simulation-mentor-unrelated-token"⟩ }
  let drawn : CardDef := { filler with id := ⟨"simulation-mentor-drawn-card"⟩ }
  let (ready, objective, neutral) ← placeReward (table [mentor, shield, another, prize, filler, drawn])
  let (withDeck, _) ← placeCard ready payer .deck drawn
  let (withMentor, source) ← readyMentor withDeck mentor earlier reveal
  let produce (state : GameState) : Option (GameState × Bool) := do
    let id := if rightToken then shield.id else another.id
    let (created, _) ← runEffect { state with pending := .flushTriggers :: state.pending }
      source [.prim (.createToken .controller id 1)]
    if created.pendingTriggers.isEmpty then some (created, false) else do
      let (credited : GameState) ← resolveSingleTrigger created
      let graduated ← if (credited.locate source).isNone then
        finishMentorSearch credited objective neutral else some credited
      return (graduated, true)
  let (once, triggered) ← produce withMentor
  let (twice, again) ← produce once
  let qualifies := rightToken && reveal
  let done := qualifies && earlier + 1 ≥ 3
  return triggered == qualifies && !again &&
    graduated twice source == done &&
    (done || countLesson twice source == earlier + if qualifies then 1 else 0) &&
    (twice.zone (.player payer .hand)).length == (if qualifies then 1 else 0) &&
    (twice.zone (.player payer .permanent)).length == 2

#guard [0, 2].all fun earlier => [true, false].all fun rightToken => [true, false].all fun face =>
  librarianScenario earlier rightToken face == some true

-- BOL006, CHN006, and PSM007 each apply the same one-point Spellvoid
-- prevention in a different equipment slot.
private def spellFrayScenario (slot : ZoneKind) (tag : Subtype) (arcane accept : Bool) : Option Bool := do
  let gear : CardDef :=
    { id := ⟨"simulation-launch-spellvoid-equipment"⟩
      front := { name := "Test launch Spellvoid equipment", types := [.equipment], subtypes := [tag]
                 defense := some 0, keywords := [.spellvoid 1] } }
  let (state, id) ← placeCard (table [gear]) payer slot gear
  let kind := if arcane then DamageKind.arcane else .physical
  let replacement : ReplacementEffect :=
    { id := 1, source := id, controller := payer, stage := .prevention, action := .spellvoidPrevent 1,
      optional := true }
  let outcome := applyReplacementPipeline (if accept then [1] else []) [replacement] { event := .damage payer kind 2 }
  let (damaged, _) := settleDamage state payer kind outcome
  let pays := arcane && accept
  return (damaged.zone (.player payer slot)).isEmpty == pays &&
    (damaged.zone (.player payer .graveyard)).length == (if pays then 1 else 0) &&
    damaged.lifeOf payer == (if pays then 19 else 18)

#guard ([(.chest, .chest), (.arms, .arms), (.legs, .legs)] : List (ZoneKind × Subtype)).all
  fun (slot, tag) => [true, false].all fun arcane => [true, false].all fun accept =>
    spellFrayScenario slot tag arcane accept == some true

end FabTest.MonLaunchDeckSimulations
