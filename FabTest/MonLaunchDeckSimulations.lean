module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures
import Fab.Rules.Deck
meta import Fab.Rules.Deck

/-! # Rules introduced only in the Monarch launch decks -/

namespace FabTest.MonLaunchDeckSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := { GameConfig.ccDuel with format := .blitz }, cards := ⟨cards⟩
      turn := 3, active := some payer, turnOrder := [payer, opponent], phase := .actionPhase
      pending := [.priority payer 0] }
  ((initial.setLife payer 20).setLife opponent 20).setPool payer { resources := 4, actionPoints := 2 }

private def runEffect (state : GameState) (id : ObjId) (effects : List Effect) : Option (GameState × List Event) :=
  (advance 64 { state with pending := .run payer id false [] effects :: state.pending } []).toOption

private def lesson : CounterKind := .named "lesson"

private def offerMentor (state : GameState) (id : ObjId) : Option GameState :=
  if state.phase == .startPhase && state.active == some payer && canTurnArsenalCardFaceUp state payer id then
    (runEffect state id [.may .nop .nop]).map Prod.fst
  else none

private def readyMentor (state : GameState) (mentor : CardDef) (count : Nat) (reveal : Bool) :
    Option (GameState × ObjId) := do
  let (staged, id) ← placeCard state payer .arsenal mentor
  let hidden := updateSingleObject staged id (fun o => { (o.addCounterVal lesson count) with faceDown := true })
  let atStart := { hidden with phase := .startPhase }
  let offered ← offerMentor atStart id
  let chosen ← runActions offered [⟨.player payer, .pickMay reveal⟩]
  let pay : ActivationPayment :=
    { source := id, index := 0, origin := .player payer .arsenal, owner := payer
      destroySource := false, tracksTurnLimit := false
      turnArsenalFaceUp := some (payer, id) }
  let (turned, events) ← if reveal then payActivationSource chosen pay
    else some (chosen, [])
  if (offerMentor hidden id).isNone && (offerMentor { atStart with active := some opponent } id).isNone &&
      (turned.obj? id).any (fun o => o.faceDown == !reveal) &&
      events.contains (.revealed payer id mentor.id) == reveal then
    some ({ turned with phase := .actionPhase }, id)
  else none

private def mentorCard (klass : ClassType) : CardDef :=
  { id := ⟨"simulation-launch-mentor"⟩
    front := { name := "Test launch mentor", supertypes := [.class_ klass], types := [.mentor], defense := some 3 } }

private def mentorDeckScenario (klass : ClassType) : Bool :=
  let mentor := mentorCard klass
  let hero (className : ClassType) (young : Bool) : CardDef :=
    { id := ⟨"simulation-mentor-hero"⟩
      front := { name := "Test hero", types := [.hero], supertypes := [.class_ className]
                 subtypes := if young then [.young] else [], life := some (if young then 20 else 40) } }
  let allowed (chosen : CardDef) :=
    chosen.isYoungHero && decide (CardAllowedForHero ⟨[mentor]⟩ chosen mentor.id)
  allowed (hero klass true) && !allowed (hero klass false) && !allowed (hero .guardian true)

#guard [.warrior, .runeblade, .brute, .illusionist].all mentorDeckScenario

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

private def mentorCredit (state : GameState) (id : ObjId) (amount goal : Nat) (objective neutral : ObjId) :
    Option GameState := do
  if !faceUp state id || amount == 0 then some state else
    let (credited, _) ← runEffect state id [.prim (.addCounter .self_ lesson (.const amount))]
    if countLesson credited id < goal then some credited else
      let effects : List Effect := [.prim (.banish .self_ false),
        .prim (.searchDeck .controller { keywords := [.specialization "Test Hero"] }
          (some 1) .arsenal true none)]
      let (picking, _) ← runEffect credited id effects
      let choose (card : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard card⟩
      if (legalActions picking).contains (choose (some neutral)) then none else
        let shuffling ← runActions picking [choose (some objective), choose none]
        runActions shuffling [⟨.chance, .shuffleOrder (shuffling.zone (.player payer .deck)).reverse⟩]

private def graduated (state : GameState) (source : ObjId) : Bool :=
  (state.locate source).isNone &&
    (state.zone (.player payer .banished)).any (fun id =>
      (state.objectFace? id).any (·.types.contains .mentor)) &&
    (state.zone (.player payer .arsenal)).any (fun id =>
      faceUp state id && (state.cardDefOf? id).any (·.id == prize.id))

-- BOL002 applies a bonus to one-handed weapons. Positive hits from either
-- weapon size supply lessons, and reaching the third swaps the mentor out.
private def minervaScenario (oneHand reveal hit : Bool) (earlier : Nat) : Option Bool := do
  let mentor := mentorCard .warrior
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
  let mod : ContinuousEffect :=
    { id := holding.nextTimestamp, source, controller := payer, target := .obj blade,
      op := .addPower 1, duration := .thisTurn, timestamp := ⟨holding.nextTimestamp⟩ }
  let adjustWeapon (state : GameState) :=
    let others := state.activeEffects.filter (·.source != source)
    { state with activeEffects := if faceUp state source && oneHand then mod :: others else others }
  let fighting := adjustWeapon holding
  let defending ← runActions fighting (⟨.player payer, .attackWeapon blade⟩ :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let guarded ← if hit then some defending else runActions defending [⟨.player opponent, .defendCard block⟩]
  let dealt ← runActions guarded (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let actual ← dealt.combat.bind CombatChain.activeLink?
  let moved ← mentorCredit dealt source (if actual.hit then 1 else 0) 3 objective neutral
  let advancement := reveal && hit
  let done := advancement && earlier + 1 ≥ 3
  return linkAttackPower defending link == (if reveal && oneHand then 3 else 2) &&
    actual.hit == hit && graduated moved source == done &&
    objEffectivePower (adjustWeapon moved) blade == some (if reveal && oneHand && !done then 3 else 2) &&
    (done || countLesson moved source == earlier + if advancement then 1 else 0)

#guard [true, false].all fun size => [true, false].all fun face => [true, false].all fun hit =>
  [0, 2].all fun lessons => minervaScenario size face hit lessons == some true

private def basicAction (attack : Bool) : CardDef :=
  { id := ⟨"simulation-mentor-observed-action"⟩
    front := { name := "Test observed action", types := [.action], subtypes := if attack then [.attack] else []
               power := if attack then some 3 else none, cost := some { actionPoints := 1 } } }

private def playedAs (board : GameState) (events : List Event) (id : ObjId) (attack : Bool) : Bool :=
  events.any fun
    | .moved old layer (.player player .hand) .stack =>
      old == id && player == payer && (board.objectFace? layer).any (fun c =>
        c.types.contains .action && c.subtypes.contains .attack == attack)
    | _ => false

-- CHN002 counts damage actually dealt to both heroes after prevention.
private def sutcliffeScenario (attack reveal shieldSelf shieldRival : Bool)
    (multiplayer : Bool := false) : Option Bool := do
  let mentor := mentorCard .runeblade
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
  let (paid, es) ← (step 64 holding ⟨.player payer, .playCard id⟩).toOption
  let protect (acc : GameState) (player : PlayerId) :=
    (execPrim acc player source [] (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane))).1
  let ownShield := if shieldSelf then protect paid payer else paid
  let defended := if shieldRival then protect ownShield opponent else ownShield
  let applies := faceUp defended source && playedAs paid es id false
  let pings := defended.turnOrder.map fun player =>
    Effect.prim (.dealDamage .arcane (.seated player) (.const 1))
  let (pinged, events) ← if applies then runEffect defended source pings else some (defended, [])
  let amount := events.foldl (fun sum event => match event with
    | .damageDealt _ .arcane n => sum + n
    | _ => sum) 0
  let result ← mentorCredit pinged source amount 3 objective neutral
  let gained : Nat := (if applies && !shieldSelf then 1 else 0) +
    (if applies && !shieldRival then 1 else 0) + (if applies && multiplayer then 2 else 0)
  let finished := gained ≥ 2
  return applies == (reveal && !attack) && amount == gained &&
    result.lifeOf payer == (if applies && !shieldSelf then 19 else 20) &&
    result.lifeOf opponent == (if applies && !shieldRival then 19 else 20) &&
    graduated result source == finished &&
    (!multiplayer || ([⟨2⟩, ⟨3⟩] : List PlayerId).all (fun p => result.lifeOf p == if applies then 19 else 20)) &&
    (finished || countLesson result source == 1 + gained)

#guard [true, false].all fun attack => [true, false].all fun face =>
  [true, false].all fun us => [true, false].all fun them => sutcliffeScenario attack face us them == some true
#guard sutcliffeScenario false true true true true == some true

-- LEV002 uses the card actually banished from the deck to modify the paid
-- attack and add a lesson. Low-power cards still leave the deck.
private def barthimontScenario (high reveal : Bool) : Option Bool := do
  let mentor := mentorCard .brute
  let attack := basicAction true
  let offering : CardDef :=
    { id := ⟨"simulation-mentor-discovery"⟩
      front := { name := "Test banishment offering", types := [.action], power := some (if high then 6 else 5) } }
  let (ready, objective, neutral) ← placeReward (table [mentor, attack, offering, prize, filler])
  let (withDeck, candidate) ← placeCard ready payer .deck offering
  let (withMentor, source) ← readyMentor withDeck mentor 1 reveal
  let (holding, id) ← placeInHand withMentor payer attack
  let (paid, es) ← (step 64 holding ⟨.player payer, .playCard id⟩).toOption
  let [layer] ← some (paid.zone .stack) | none
  let shouldBanish := faceUp paid source && playedAs paid es id true
  let (banished, events) ← if shouldBanish then runEffect paid source [.prim (.banishTopDeck .controller 1 false)]
    else some (paid, [])
  let qualified := events.any fun
    | .moved old id' (.player owner .deck) (.player dest .banished) =>
      old == candidate && owner == payer && dest == payer &&
        (objEffectivePower banished id').any (fun p => p ≥ 6)
    | _ => false
  let mod := Effect.grant (.paidAttack layer) (.grantKeyword .dominate) .thisChainLink
  let (armed, _) ← if qualified then runEffect banished source [mod] else some (banished, [])
  let awarded ← mentorCredit armed source (if qualified then 1 else 0) 2 objective neutral
  let defending ← runActions awarded (passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  return (banished.locate candidate).isNone == reveal && qualified == (reveal && high) &&
    linkHasKeyword defending link .dominate == qualified &&
    graduated defending source == qualified && (qualified || countLesson defending source == 1)

#guard [true, false].all fun high => [true, false].all fun face => barthimontScenario high face == some true

-- PSM002 counts only the named token and records its use when the trigger
-- is queued. A later token in the same turn cannot draw another card.
private def librarianScenario (earlier : Nat) (rightToken reveal : Bool) : Option Bool := do
  let mentor := mentorCard .illusionist
  let shield : CardDef :=
    { id := ⟨"simulation-mentor-specific-ward-token"⟩
      front := { name := "Test relevant token", types := [.token], subtypes := [.aura] } }
  let another := { shield with id := ⟨"simulation-mentor-unrelated-token"⟩ }
  let drawn : CardDef := { filler with id := ⟨"simulation-mentor-drawn-card"⟩ }
  let (ready, objective, neutral) ← placeReward (table [mentor, shield, another, prize, filler, drawn])
  let (withDeck, _) ← placeCard ready payer .deck drawn
  let (withMentor, source) ← readyMentor withDeck mentor earlier reveal
  let produce (state : GameState) : Option (GameState × Bool) := do
    let id := if rightToken then shield.id else another.id
    let (created, _) ← runEffect state source [.prim (.createToken .controller id 1)]
    let previous := state.zone (.player payer .permanent)
    let correctKind := (created.zone (.player payer .permanent)).any fun token =>
      !previous.contains token && (created.cardDefOf? token).any (·.id == shield.id)
    let trigger : PendingTrigger :=
      { id := 0, source, sourceLki := captureLki created source payer, controller := payer
        effect := .prim (.draw .controller (.const 1)) }
    let queued := queueCardTriggers created (if correctKind && faceUp created source then [(trigger, true)] else [])
    if queued.pendingTriggers.isEmpty then some (queued, false) else
      let [pending] ← some queued.pendingTriggers | none
      let (prompt, _) ← (advance 64 { queued with pending := .flushTriggers :: queued.pending } []).toOption
      let drawn ← runActions prompt ([⟨.player payer, .pickTriggerStart payer⟩,
        ⟨.player payer, .pickTrigger pending.id⟩] ++ passBoth)
      let earned ← mentorCredit drawn source 1 3 objective neutral
      some (earned, true)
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
