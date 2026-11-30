module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Crucible of War hero rule simulations -/

namespace FabTest.CruHeroSimulations

open Fab FabTest.CruSimulationFixtures

private def heroBoard (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((initial.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }

-- CRU097 uses a deck-building exception for specializations and a mandatory
-- hero copy that preserves changes to life and augments owned cards' classes
-- (CR 2.5.3, 6.3.2, 8.3.16).
private def permittedByShape (card : CardDef) : Bool :=
  card.isDeckCard && (!card.specializations.isEmpty ||
    card.front.supertypes.any (fun kind => kind == .generic || kind == .class_ .shapeshifter))

private def recalculateHeroLife (before after : GameState) (player : PlayerId)
    (hero : ObjId) : GameState :=
  let oldBase := ((before.characteristics hero).bind (·.life)).getD 0
  let newBase := ((after.characteristics hero).bind (·.life)).getD 0
  let life := max 0 (before.lifeOf player + newBase - oldBase)
  checkHeroDefeat (after.setLife player life)

private def copyHeroForTurn (state : GameState) (source target : ObjId) :
    Option (GameState × Nat) := do
  let sourceObj ← state.obj? source
  let targetFace ← state.objectFace? target
  if state.phase != .actionPhase || state.active != some sourceObj.controller ||
      !targetFace.hasType .hero || !(state.locate target).any (·.isArena) then none
  else
    let id := state.nextTimestamp
    let effect : ContinuousEffect :=
      { id, source, controller := sourceObj.controller, target := .obj source
        op := .copyFace targetFace, duration := .whileSourceInArena, timestamp := ⟨id⟩ }
    let changed := { state with
      activeEffects := state.activeEffects ++ [effect], nextTimestamp := id + 1 }
    return (recalculateHeroLife state changed sourceObj.controller source, id)

private def cardClassesWhileCopied (state : GameState) (copyEffect : Nat) (card : ObjId) :
    List Supertype :=
  let existing := ((state.characteristics card).map (·.supertypes)).getD []
  match state.activeEffects.find? (·.id == copyEffect), state.obj? card with
  | some effect, some obj =>
    if obj.owner != effect.controller || obj.kind.phys?.isNone then existing else
      let classes := ((state.characteristics effect.source).map (·.supertypes)).getD []
      classes.foldl (fun types kind =>
        match kind with
        | .class_ _ => insertUnique kind types
        | _ => types) existing
  | _, _ => existing

private def heroCopyScenario (lostLife : Nat) : Option Bool := do
  let original : CardDef :=
    { id := ⟨"simulation-copying-hero"⟩
      front := { name := "Test copying hero", types := [.hero], subtypes := [.young]
                 supertypes := [.class_ .shapeshifter], life := some 20, intellect := some 4 } }
  let alternate : CardDef :=
    { id := ⟨"simulation-copy-target"⟩
      front := { name := "Test target hero", types := [.hero], subtypes := [.young]
                 supertypes := [.class_ .wizard], life := some 15, intellect := some 3 } }
  let card (name : String) (kind : Supertype) (keywords : List KeywordInst := []) : CardDef :=
    { id := ⟨name⟩, front := { name, types := [.action], supertypes := [kind], keywords } }
  let generic := card "Test generic action" .generic
  let shape := card "Test shapeshifter action" (.class_ .shapeshifter)
  let specialized := card "Test different class specialization" (.class_ .ninja)
    [.specialization "Test third hero"]
  let sameClass := card "Test wizard action" (.class_ .wizard)
  let initial := heroBoard [original, alternate, generic, shape, specialized, sameClass]
  let damaged := initial.setLife payer (20 - Int.ofNat lostLife)
  let (withHero, heroId) ← placeCard damaged payer .hero original
  let (withTarget, targetId) ← placeCard withHero opponent .hero alternate
  let (withDeck, owned) ← placeCard withTarget payer .deck specialized
  let (withOtherHand, enemyCard) ← placeInHand withDeck opponent generic
  let (ready, grantedAway) ← placeCard withOtherHand payer .permanent generic
  let possessed := updateSingleObject ready grantedAway (fun obj => { obj with controller := opponent })
  let (copied, copyEffect) ← copyHeroForTurn possessed heroId targetId
  let (selfCopy, selfEffect) ← copyHeroForTurn possessed heroId heroId
  let hasClass (state : GameState) (id : ObjId) (kind : Supertype) :=
    (cardClassesWhileCopied state copyEffect id).contains kind
  let checks := permittedByShape generic && permittedByShape shape && permittedByShape specialized &&
    !permittedByShape sameClass && !permittedByShape alternate &&
    (copyHeroForTurn possessed heroId grantedAway).isNone &&
    (copyHeroForTurn { possessed with active := some opponent } heroId targetId).isNone &&
    (copied.characteristics heroId).any (fun chars =>
      chars.name == alternate.front.name && chars.life == some 15 && chars.controller == payer) &&
    copied.intellectOf payer == 3 && copied.lifeOf opponent == 20 &&
    hasClass copied owned (.class_ .wizard) && hasClass copied grantedAway (.class_ .wizard) &&
    hasClass copied owned (.class_ .ninja) && !hasClass copied enemyCard (.class_ .wizard) &&
    (cardClassesWhileCopied selfCopy selfEffect owned).contains (.class_ .shapeshifter)
  if lostLife >= 15 then
    return checks && copied.lifeOf payer == 0 && copied.result == some (.won [opponent])
  else
    let (moved, inHand) ← moveObj copied owned (.player payer .hand)
    let lower := moved.setLife payer (moved.lifeOf payer - 2)
    let opponentTurn := { lower with active := some opponent, turn := 4 }
    let nextStart := { opponentTurn with
      active := some payer, turn := 5, phase := .startPhase
      activeEffects := opponentTurn.activeEffects.filter (·.id != copyEffect) }
    let restored := recalculateHeroLife opponentTurn nextStart payer heroId
    return checks && copied.lifeOf payer == 15 - Int.ofNat lostLife && copied.result.isNone &&
      (opponentTurn.characteristics heroId).any (·.name == alternate.front.name) &&
      hasClass opponentTurn inHand (.class_ .wizard) &&
      restored.lifeOf payer == 18 - Int.ofNat lostLife && restored.intellectOf payer == 4 &&
      !hasClass restored inHand (.class_ .wizard) &&
      (restored.characteristics heroId).any (·.name == original.front.name)

#guard heroCopyScenario 5 == some true
#guard heroCopyScenario 16 == some true

-- CRU099 responds to the zone-change event and its destination object,
-- independently of the particular effect that put the card there (CR 3.3, 6.6).
private def installBanishedItems (state : GameState) (events : List Event) :
    Option GameState :=
  events.foldlM (fun board event =>
    match event with
    | .moved _ id (.player owner .deck) (.player destination .banished) =>
      let eligible := owner == payer && destination == payer &&
        (board.obj? id).any (fun obj => !obj.faceDown) &&
        (board.characteristics id).any (fun chars =>
          chars.subtypes.contains .item &&
          chars.supertypes.contains (.class_ .mechanologist) &&
          chars.cost.any (fun cost => cost.resources <= 2))
      if eligible then (moveObj board id (.player payer .permanent)).map Prod.fst else some board
    | _ => some board) state

private def banishedItemScenario (cost : Nat) (mechanologist item fromDeck faceUp : Bool) :
    Option Bool := do
  let hero : CardDef :=
    { id := ⟨"simulation-banish-observer-hero"⟩
      front := { name := "Test hero", types := [.hero], subtypes := [.young]
                 life := some 20, intellect := some 3 } }
  let candidate : CardDef :=
    { id := ⟨"simulation-banish-item-candidate"⟩
      front := { name := "Test candidate", types := [.action]
                 subtypes := if item then [.item] else [.attack]
                 supertypes := if mechanologist then [.class_ .mechanologist] else [.generic]
                 cost := some { actionPoints := 1, resources := cost }
                 entryCounters := if item then [(.steam, 1)] else [] } }
  let attack : CardDef :=
    { id := ⟨"simulation-boost-banish-source"⟩
      front := { name := "Test boost", types := [.action], subtypes := [.attack], power := some 2
                 cost := some { actionPoints := 1 }, keywords := [.boost] } }
  let (installed, _) ← placeCard (heroBoard [hero, candidate, attack]) payer .hero hero
  let origin := if fromDeck then ZoneKind.deck else .hand
  let (withCandidate, candidateId) ← placeCard installed payer origin candidate
  let (ready, attackId) ← placeInHand withCandidate payer attack
  let banishedZone := Zone.player payer .banished
  let arena := Zone.player payer .permanent
  let (banished, firstId) ← moveObj ready candidateId banishedZone .top (!faceUp)
  let direct ← installBanishedItems banished [.moved candidateId firstId (.player payer origin) banishedZone]
  let found := fromDeck && faceUp && mechanologist && item && cost <= 2
  let installedCorrectly (state : GameState) :=
    (state.zone arena).length == (if found then 1 else 0) &&
    (state.zone banishedZone).length == (if found then 0 else 1) &&
    ((state.zone arena).all fun id =>
      (state.cardDefOf? id).any (·.id == candidate.id) &&
      (state.obj? id).any (fun obj => obj.counterCount .steam == 1))
  if !fromDeck || !faceUp then return installedCorrectly direct
  else
    let choosing ← runActions ready [⟨.player payer, .playCard attackId⟩]
    let (paid, events) ← (step 64 choosing ⟨.player payer, .pickMay true⟩).toOption
    let boosted ← installBanishedItems paid events
    let (withSecond, secondId) ← placeCard boosted payer .deck candidate
    let (nextBanished, nextId) ← moveObj withSecond secondId banishedZone
    let again ← installBanishedItems nextBanished [.moved secondId nextId (.player payer .deck) banishedZone]
    return installedCorrectly direct && installedCorrectly boosted &&
      again.intellectOf payer == 3 && endPhaseDrawFrames installed payer == [.draw payer 3] &&
      (again.zone arena).length == (if found then 2 else 0)

#guard banishedItemScenario 2 true true true true == some true
#guard banishedItemScenario 0 true true true true == some true
#guard banishedItemScenario 3 true true true true == some true
#guard banishedItemScenario 2 false true true true == some true
#guard banishedItemScenario 2 true false true true == some true
#guard banishedItemScenario 2 true true false true == some true
#guard banishedItemScenario 2 true true true false == some true

-- CRU118 compares the current life totals separately for each clause (CR 2.5, 5.2, 8.5.7).
private def uniqueExtreme (state : GameState) (compareLife : Int → Int → Bool) :
    Option PlayerId :=
  let players := allPlayers state.playerCount
  players.find? fun p =>
    players.all fun other => p == other || compareLife (state.lifeOf p) (state.lifeOf other)

private def resolveLifeTrade (state : GameState) (source : ObjId) (item : CardId) : GameState :=
  let loss := match uniqueExtreme state (· > ·) with
    | none => state
    | some high =>
      let damaged := (execPrim state payer source [] (.loseLife (.seated high) (.const 1))).1
      (execPrim damaged payer source [] (.createToken (.seated high) item 1)).1
  match uniqueExtreme loss (· < ·) with
  | none => loss
  | some low => (execPrim loss payer source [] (.gainLife (.seated low) (.const 1))).1

private def lifeTradeScenario (life expectedTokens expectedLife : List Int) : Option Bool := do
  let merchant : CardDef :=
    { id := ⟨"simulation-merchant-hero"⟩
      front := { name := "Test merchant", types := [.hero], subtypes := [.young]
                 supertypes := [.class_ .merchant], life := some 20, intellect := some 4
                 abilities := [.activated .action true { actionPoints := 1, resources := 3 }
                   [] none true { body := .nop }] } }
  let token : CardDef :=
    { id := ⟨"simulation-life-trade-reward"⟩
      front := { name := "Test item reward", types := [.token], subtypes := [.item] } }
  let players := allPlayers life.length
  let config : GameConfig := if life.length == 2 then GameConfig.ccDuel
    else { format := .upf, mode := .upf life.length, ruleSet := .coreOnly }
  let base := { heroBoard [merchant, token] with config, turnOrder := players }
  let funded := (players.zip life).foldl (fun s (p, total) => s.setLife p total)
    (base.setPool payer { actionPoints := 1, resources := 3 })
  let (installed, source) ← placeCard funded payer .hero merchant
  let use : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let stack ← runActions installed [use]
  let passes : List Action := players.map fun p => ⟨.player p, .pass⟩
  let resolved ← runActions stack passes
  let traded := resolveLifeTrade resolved source token.id
  let replenished := traded.setPool payer { actionPoints := 1, resources := 3 }
  let counts := players.map fun p => Int.ofNat (traded.zone (.player p .permanent)).length
  return traded.result.isNone && counts == expectedTokens && players.map traded.lifeOf == expectedLife &&
    (stack.poolOf payer).actionPoints == 0 && (traded.poolOf payer).actionPoints == 1 &&
    (traded.poolOf payer).resources == 0 && !((legalActions replenished).contains use)

#guard lifeTradeScenario [19, 21] [0, 1] [20, 20] == some true
#guard lifeTradeScenario [19, 20] [0, 1] [19, 19] == some true
#guard lifeTradeScenario [20, 21, 20] [0, 1, 0] [20, 20, 20] == some true
#guard lifeTradeScenario [20, 20, 18] [0, 0, 0] [20, 20, 19] == some true
#guard lifeTradeScenario [20, 20, 20] [0, 0, 0] [20, 20, 20] == some true

end FabTest.CruHeroSimulations
