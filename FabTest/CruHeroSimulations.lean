module

import FabCards.CRU
meta import FabCards.CRU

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

-- Drive the actual start-of-action-phase trigger and declare its target before stacking.
private def shiyanaTrigger (state : GameState) : Option (GameState × PendingTrigger) := do
  let (ordering, _) ← (advance 64 { state with pending := [.actionPhaseStart payer] } []).toOption
  let [trigger] ← some ordering.pendingTriggers | none
  let declaring ← runActions ordering [⟨.player payer, .pickTriggerStart payer⟩]
  return (declaring, trigger)

private def heroCopyScenario (lostLife : Nat) : Option Bool := do
  let shiyana := FabCards.CRU.CRU_097
  let copiedAbility := Ability.static_ none .self_ (.forbidHandDefenseAtPowerAtMost 2)
  let alternate : CardDef :=
    { id := ⟨"simulation-copy-target"⟩
      front := { name := "Test target hero", types := [.hero], subtypes := [.young]
                 supertypes := [.talent .elemental, .class_ .guardian], life := some 15
                 intellect := some 3, abilities := [copiedAbility] } }
  let replacement : CardDef := { alternate with id := ⟨"simulation-replacement-target"⟩ }
  let card (name : String) (kind : Supertype) (keywords : List KeywordInst := []) : CardDef :=
    { id := ⟨name⟩, front := { name := name, types := [.action], supertypes := [kind], keywords
                               cost := some { actionPoints := 1 }, subtypes := [.attack], power := some 2 } }
  let generic := card "Test generic attack" .generic
  let shape := card "Test shapeshifter attack" (.class_ .shapeshifter)
  let specialized := card "Test different class specialization" (.class_ .ninja)
    [.specialization "Test third hero"]
  let guardian := card "Test guardian attack" (.class_ .guardian)
  let block : CardDef :=
    { id := ⟨"simulation-copy-opponent-block"⟩, front := {
        name := "Test defense from hand", types := [.action], supertypes := [.generic], defense := some 2 } }
  let initial := heroBoard [shiyana, alternate, replacement, generic, shape, specialized, guardian, block]
  let damaged := (initial.setLife payer (20 - Int.ofNat lostLife)).setPool payer {}
  let (withHero, heroId) ← placeCard damaged payer .hero shiyana
  let (withTarget, targetId) ← placeCard withHero opponent .hero alternate
  let (withDeck, owned) ← placeCard withTarget payer .deck specialized
  let (withOtherHand, enemyCard) ← placeInHand withDeck opponent block
  let (withPermanent, grantedAway) ← placeCard withOtherHand payer .permanent generic
  let (ready, attack) ← placeInHand withPermanent payer generic
  let renamed : ContinuousEffect :=
    { id := ready.nextTimestamp, source := targetId, controller := opponent, target := .obj targetId
      op := .setName "Non-copying name modification", timestamp := ⟨ready.nextTimestamp⟩ }
  let renamedTarget := { ready with activeEffects := [renamed], nextTimestamp := ready.nextTimestamp + 1 }
  let possessed := updateSingleObject renamedTarget grantedAway (fun obj => { obj with controller := opponent })
  let (declaring, trigger) ← shiyanaTrigger possessed
  let choose (target : PlayerId) : Action := ⟨.player payer, .pickTrigger trigger.id (some target)⟩
  let choices := legalFrameActions declaring
  let mandatory := choices == [choose payer, choose opponent] &&
    (runActions declaring [⟨.player payer, .pickTrigger trigger.id⟩]).isNone
  let stacked ← runActions declaring [choose opponent]
  let selfCopy ← runActions declaring (choose payer :: passBoth)
  let (withoutTarget, _) ← moveObj stacked targetId (.player opponent .graveyard)
  let (differentHero, _) ← placeCard withoutTarget opponent .hero replacement
  let stale ← runActions differentHero passBoth
  let copied ← runActions stacked passBoth
  let guardianFilter : CardFilter := { supertypes := [.class_ .guardian] }
  let modifier : ContinuousEffect :=
    { id := copied.nextTimestamp, source := targetId, controller := opponent
      target := .matchingAllCards guardianFilter, op := .addPower 2, timestamp := ⟨copied.nextTimestamp⟩ }
  let earlierStage := { modifier with id := copied.nextTimestamp + 1, op := .addSubtype .ally }
  let classified := { copied with activeEffects := copied.activeEffects ++ [modifier, earlierStage] }
  let hasClass (state : GameState) (id : ObjId) (kind : Supertype) :=
    (state.characteristics id).any (fun chars => chars.supertypes.contains kind) &&
    (state.objectFace? id).any (fun face => face.supertypes.contains kind)
  let legalFor (hero candidate : CardDef) := decide (CardAllowedForHero initial.cards hero candidate.id)
  let checks := shiyana.status == .full && mandatory &&
    legalFor shiyana generic && legalFor shiyana shape && legalFor shiyana specialized &&
    !legalFor shiyana guardian && !legalFor shiyana alternate && !legalFor alternate specialized &&
    legalFor alternate guardian && (stale.objectFace? heroId).any (·.name == shiyana.front.name) &&
    (copied.characteristics heroId).any (fun chars =>
      chars.name == alternate.front.name && chars.life == some 15 && chars.controller == payer) &&
    (copied.objectFace? heroId).any (fun face => face.abilities == [copiedAbility] &&
      face.supertypes.contains (.talent .elemental)) &&
    copied.intellectOf payer == 3 && copied.lifeOf opponent == 20 &&
    hasClass copied owned (.class_ .guardian) && hasClass copied grantedAway (.class_ .guardian) &&
    hasClass copied owned (.class_ .ninja) && !hasClass copied enemyCard (.class_ .guardian) &&
    !hasClass copied owned (.talent .elemental) && !hasClass copied attack (.talent .elemental) &&
    (classified.characteristics attack).any (fun chars => chars.power == some 4 && !chars.subtypes.contains .ally) &&
    hasClass selfCopy owned (.class_ .shapeshifter)
  if lostLife >= 15 then
    return checks && copied.lifeOf payer == 0 && copied.result == some (.won [opponent])
  else
    let defending ← runActions copied (⟨.player payer, .playCard attack⟩ :: (passBoth ++ passBoth))
    let selfDefending ← runActions selfCopy (⟨.player payer, .playCard attack⟩ :: (passBoth ++ passBoth))
    let defend := ⟨.player opponent, .defendCard enemyCard⟩
    let copiedDefenseRule := (legalFrameActions selfDefending).contains defend &&
      !(legalFrameActions defending).contains defend
    let silencing : ContinuousEffect :=
      { id := copied.nextTimestamp, controller := opponent, target := .obj heroId, source := targetId
        op := .loseAllAbilities, duration := .thisTurn, timestamp := ⟨copied.nextTimestamp⟩ }
    let blanked := { copied with activeEffects := copied.activeEffects ++ [silencing] }
    let (moved, inHand) ← moveObj copied owned (.player payer .hand)
    let lower := moved.setLife payer (moved.lifeOf payer - 2)
    let (opponentTurn, _) ← (advance 64 { lower with pending := [.beginTurn] } []).toOption
    let (restored, _) ← (advance 64 { opponentTurn with pending := [.beginTurn] } []).toOption
    return checks && copiedDefenseRule && !hasClass blanked owned (.class_ .guardian) &&
      copied.lifeOf payer == 15 - Int.ofNat lostLife && copied.result.isNone &&
      opponentTurn.active == some opponent && opponentTurn.lifeOf payer == 13 - Int.ofNat lostLife &&
      (opponentTurn.characteristics heroId).any (·.name == alternate.front.name) &&
      hasClass opponentTurn inHand (.class_ .guardian) &&
      restored.active == some payer && restored.lifeOf payer == 18 - Int.ofNat lostLife &&
      restored.intellectOf payer == 4 && restored.pendingTriggers.length == 1 &&
      !hasClass restored inHand (.class_ .guardian) &&
      (restored.characteristics heroId).any (·.name == shiyana.front.name)

#guard heroCopyScenario 5 == some true
#guard heroCopyScenario 16 == some true

-- An owned non-Wizard becomes a legal Storm Striders play and consumes its permission.
private def copiedWizardTimingScenario : Option Bool := do
  let shiyana := FabCards.CRU.CRU_097
  let kano := FabCards.ARC.ARC_114
  let boots := FabCards.ARC.ARC_116
  let generic : CardDef :=
    { id := ⟨"simulation-copy-timed-action"⟩, front := {
        name := "Test generic non-attack action", supertypes := [.generic], types := [.action]
        cost := some { actionPoints := 1 }, playEffect := some { body := .nop } } }
  let (installed, _) ← placeCard (heroBoard [shiyana, kano, boots, generic]) payer .hero shiyana
  let (withKano, _) ← placeCard (installed.setLife opponent 15) opponent .hero kano
  let (withBoots, bootsId) ← placeCard withKano payer .legs boots
  let (ready, cardId) ← placeInHand withBoots payer generic
  let (declaring, trigger) ← shiyanaTrigger ready
  let copied ← runActions declaring (⟨.player payer, .pickTrigger trigger.id (some opponent)⟩ :: passBoth)
  let funded := copied.setPool payer { copied.poolOf payer with resources := 1 }
  let timed ← runActions funded (⟨.player payer, .activateAbility bootsId 0 none⟩ :: passBoth)
  let cast : Action := ⟨.player payer, .playCard cardId true⟩
  let played ← runActions timed [cast]
  return (legalFrameActions timed).contains cast && (played.poolOf payer).actionPoints == (funded.poolOf payer).actionPoints &&
    !(played.activeEffects.any fun effect => match effect.op with
      | .nextCardAsInstant .. => true
      | _ => false)

#guard copiedWizardTimingScenario == some true

-- Reverting from a higher base life can defeat Shiyana before a new copy trigger occurs.
#guard (do
  let shiyana := FabCards.CRU.CRU_097
  let rhinar := FabCards.WTR.WTR_001
  let (installed, source) ← placeCard (heroBoard [shiyana, rhinar]) payer .hero shiyana
  let (ready, _) ← placeCard (installed.setLife opponent 40) opponent .hero rhinar
  let (declaring, trigger) ← shiyanaTrigger ready
  let copied ← runActions declaring (⟨.player payer, .pickTrigger trigger.id (some opponent)⟩ :: passBoth)
  let injured := copied.setLife payer 3
  let (opponentTurn, _) ← (advance 64 { injured with pending := [.beginTurn] } []).toOption
  let (defeated, _) ← (advance 64 { opponentTurn with pending := [.beginTurn] } []).toOption
  return copied.lifeOf payer == 40 && opponentTurn.result.isNone && defeated.lifeOf payer == 0 &&
    defeated.result == some (.won [opponent]) &&
    (defeated.objectFace? source).any (·.name == shiyana.front.name) &&
    defeated.pendingTriggers.isEmpty : Option Bool) == some true

private def resolveDollTrigger (state : GameState) : Option GameState := do
  if state.pendingTriggers.isEmpty then return state
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def resolveDeckMove (state : GameState) (event : Event) : Option GameState := do
  let observed := queueRuleEventTriggers state [event]
  let (ordering, _) ← (advance 64 { observed with pending := [.flushTriggers, .priority payer 0] } []).toOption
  resolveDollTrigger ordering

-- Data Doll triggers for the newly banished public object and works on repeated banishments.
private def banishedItemScenario (cost : Nat) (mechanologist item fromDeck faceUp : Bool) :
    Option Bool := do
  let hero := FabCards.CRU.CRU_099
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
  let direct ← resolveDeckMove banished (.moved candidateId firstId (.player payer origin) banishedZone)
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
    let (paid, _) ← (step 64 choosing ⟨.player payer, .pickMay true⟩).toOption
    let boosted ← resolveDollTrigger paid
    let (withSecond, secondId) ← placeCard boosted payer .deck candidate
    let (nextBanished, nextId) ← moveObj withSecond secondId banishedZone
    let again ← resolveDeckMove nextBanished (.moved secondId nextId (.player payer .deck) banishedZone)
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

-- Kavdaen checks each extreme separately, using the updated life totals for the second clause.
private def lifeTradeScenario (life expectedTokens expectedLife : List Int) : Option Bool := do
  let merchant := FabCards.CRU.CRU_118
  let token := FabCards.CRU.CRU_197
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
  let traded ← runActions stack passes
  let replenished := traded.setPool payer { actionPoints := 1, resources := 3 }
  let counts := players.map fun p => Int.ofNat (traded.zone (.player p .permanent)).length
  let createdBy := (players.zip expectedTokens).filterMap fun (p, count) =>
    if count == 1 then some (p, token.id) else none
  return traded.result.isNone && counts == expectedTokens && players.map traded.lifeOf == expectedLife &&
    traded.objectsCreatedThisTurn == createdBy && traded.heroDamageThisTurn.isEmpty &&
    (stack.poolOf payer).actionPoints == 0 && (traded.poolOf payer).actionPoints == 1 &&
    (traded.poolOf payer).resources == 0 && !((legalActions replenished).contains use)

#guard lifeTradeScenario [19, 21] [0, 1] [20, 20] == some true
#guard lifeTradeScenario [19, 20] [0, 1] [19, 19] == some true
#guard lifeTradeScenario [20, 21, 20] [0, 1, 0] [20, 20, 20] == some true
#guard lifeTradeScenario [21, 20, 19] [1, 0, 0] [20, 20, 20] == some true
#guard lifeTradeScenario [20, 20, 18] [0, 0, 0] [20, 20, 19] == some true
#guard lifeTradeScenario [20, 20, 20] [0, 0, 0] [20, 20, 20] == some true

end FabTest.CruHeroSimulations
