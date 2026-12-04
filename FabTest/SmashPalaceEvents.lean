module

import FabCards.MPG
import Fab.Rules.Setup
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import Fab.Rules.Setup
meta import FabTest.CruSimulationFixtures

namespace FabTest.SmashPalaceEvents

open Fab FabCards FabTest.CruSimulationFixtures

private def strike : CardDef :=
  { id := ⟨"palace event strike"⟩
    front := {
      name := "Strike", types := [.action], subtypes := [.attack], power := some 6
      supertypes := [.generic], cost := some { actionPoints := 1 } } }

private def expensiveAction : CardDef :=
  { id := ⟨"palace event non-attack action"⟩
    front := {
      name := "Fixture non-attack", types := [.action], supertypes := [.generic]
      cost := some { actionPoints := 1, resources := 7 } } }

private def highStrike : CardDef :=
  { strike with id := ⟨"palace fixture high power"⟩, front := { strike.front with power := some 10 } }

private def lowStrike : CardDef :=
  { strike with id := ⟨"palace fixture low power"⟩, front := { strike.front with power := some 5 } }

private def palaceEvents : List CardDef :=
  [MPG.SMP_007, MPG.SMP_008, MPG.SMP_009, MPG.SMP_010, MPG.SMP_011]

private def gold : CardDef := DYN.DYN_243
private def starts : List PlayerId := [payer, opponent]
private def passSeats (seats : List PlayerId) : List Action := seats.map fun player => ⟨.player player, .pass⟩
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def board (players : List PlayerId := starts) (config : Bool := true) : GameState :=
  let heroes := [MPG.SMP_003, MPG.SMP_004, MPG.SMP_005, MPG.SMP_006]
  let initial : GameState :=
    { config := { format := .upf, mode := .upf players.length, smashPalace := config }
      cards := ⟨[strike, expensiveAction, highStrike, lowStrike, gold, WTR.WTR_075] ++ heroes ++ palaceEvents⟩
      active := some payer, turnOrder := players, phase := .startPhase, turn := 3 }
  players.foldl (fun s p => s.setLife p 20) initial

private def stackEvent (s : GameState) (cards : List CardDef)
    (rest : List Frame := []) : Option (GameState × List Event) := do
  let waiting ← addPalaceEvents s (s.nextId + 100) (cards.map (·.id))
  (advance 128 { waiting with pending := .actionPhaseStart payer :: rest } []).toOption

private def openGame : Option Bool := do
  let sample := board
  let decks := [MPG.SMP_003, MPG.SMP_004].map fun card => DeckList.mk card.id (List.replicate 30 strike.id)
  let s ← GameState.initialSmashPalace sample.cards decks [MPG.SMP_011.id, MPG.SMP_007.id]
  let (ready, _) ← (step 64 s ⟨.chance, .chanceFirstChooser opponent⟩).toOption
  let seated ← runActions ready [⟨.player opponent, .pickFirstPlayer payer⟩]
  return s.config.smashPalace && (selectNextTurn seated).1 == payer &&
    (s.zone .eventDeck).length == 2 && seated.pending.contains (.chanceShuffle .eventDeck) &&
    (s.zone .eventDeck).all (fun id => (s.obj? id).any (·.faceDown))

private def jackpot : Option Bool := do
  let (s, _) ← placeCard board payer .deck strike
  let (s, _) ← placeCard s payer .deck expensiveAction
  let s := createTokens s payer gold.id 1
  let (opened, events) ← stackEvent s [MPG.SMP_011, MPG.SMP_007]
  let stack ← (opened.zone .stack).head?
  let resolved ← runActions opened passBoth
  let deck := (resolved.zone .eventDeck).filterMap fun id => (resolved.cardDefOf? id).map (·.id)
  return events.contains (.madePublic payer stack MPG.SMP_011.id) &&
    controlledPermanentCount resolved payer gold.id == 2 && (resolved.zone (.player payer .hand)).length == 2 &&
    deck == [MPG.SMP_007.id, MPG.SMP_011.id] && (resolved.zone .stack).isEmpty &&
    (resolved.zone .eventDeck).all (fun id => (resolved.obj? id).any (·.faceDown))

private def comeback (emptyHand : Bool) : Option Bool := do
  let (s, candidate) ← placeCard board payer .graveyard expensiveAction
  let (s, attack) ← placeCard s payer .graveyard strike
  let ready ← if emptyHand then some s else (placeInHand s payer strike).map Prod.fst
  let (opened, _) ← stackEvent ready [MPG.SMP_007]
  let decision ← runActions opened passBoth
  if !emptyHand then
    let select (id : ObjId) := act (.pickShuffleCard (some id))
    let legal := legalActions decision
    let settled ← runActions decision [select candidate, act (.pickShuffleCard none)]
    return legal.contains (select candidate) && !legal.contains (select attack) &&
      ((settled.zone (.player payer .deck)).head?.bind settled.cardDefOf?).any (·.id == expensiveAction.id)
  else
    let settled ← runActions decision [act (.pickMode 1)]
    let surcharge : ContinuousEffect :=
      { id := settled.nextTimestamp, source := candidate, controller := opponent, target := .nextActionBy payer
        op := .addCostRes 2, duration := .thisTurn, timestamp := ⟨settled.nextTimestamp⟩ }
    let funded := { settled.setPool payer { actionPoints := 1, resources := 2 } with
      activeEffects := surcharge :: settled.activeEffects, nextTimestamp := settled.nextTimestamp + 1 }
    let play := act (.playCard candidate)
    let paid ← runActions funded [play]
    return (legalActions funded).contains play && !(legalActions funded).contains (act (.playCard attack)) &&
      (paid.poolOf payer).resources == 0 && (paid.zone .stack).length == 1 &&
      (settled.zone (.player payer .graveyard)).contains candidate

private def benefactor : Option Bool := do
  let (s, attack) ← placeInHand board payer strike
  let (opened, _) ← stackEvent s [MPG.SMP_008]
  let afterEvent ← runActions opened passBoth
  let triggered ← runActions afterEvent (act (.playCard attack) :: passBoth)
  let afterClash ← resolveSingleTrigger (createTokens triggered payer gold.id 1)
  let link ← afterClash.combat.bind CombatChain.activeLink?
  return controlledPermanentCount afterEvent payer gold.id == 1 &&
    linkAttackPower afterClash link == 8 && linkAttackPower (createTokens afterClash payer gold.id 1) link == 8

private def kox (noEvents : Bool) : Option Bool := do
  let s := board starts !noEvents
  let (s, source) ← placeCard s payer .hero MPG.SMP_003
  let cards := if noEvents then [] else palaceEvents
  let hidden ← addPalaceEvents s (s.nextId + 100) (cards.map (·.id))
  let oldOrder := hidden.zone .eventDeck
  let waiting := createTokens { hidden with phase := .actionPhase, pending := [.priority payer 0] } payer gold.id 1
  let waiting := waiting.setPool payer { actionPoints := 1 }
  let armed ← runActions waiting [act (.activateAbility source 0)]
  let .choosePermanentCost _ _ _ _ _ _ [coin] _ :: _ := armed.pending | none
  let shown ← runActions armed (act (.pickObjectTarget coin) :: passBoth)
  let newOrder := (oldOrder.take 3).reverse ++ oldOrder.drop 3
  let settled ← if noEvents then some shown else do
    let choices := (oldOrder.take 3).reverse.map fun id => act (.pickShuffleCard (some id))
    runActions shown (choices ++ [act (.pickShuffleCard none)])
  return settled.zone .eventDeck == newOrder &&
    controlledPermanentCount settled payer gold.id == 0 && (settled.obj? source).any (·.tapped) &&
    (settled.poolOf payer).actionPoints == 1

private def applause : Option Bool := do
  let across : PlayerId := ⟨2⟩
  let last : PlayerId := ⟨3⟩
  let seats := [payer, opponent, across, last]
  let s := board seats
  let s ← seats.foldlM (fun state player => (placeCard state player .hero MPG.SMP_003).map Prod.fst) s
  let reveals := [(payer, strike), (opponent, highStrike), (across, lowStrike), (last, strike)]
  let s ← reveals.foldlM (fun state (player, card) => (placeCard state player .deck card).map Prod.fst) s
  let (opened, _) ← stackEvent s [MPG.SMP_009]
  let mid ← runActions opened ((passSeats seats).take 3)
  let (deciding, events) ← (step 128 mid ⟨.player last, .pass⟩).toOption
  let winners := events.filterMap fun
    | .clashed first second winner => some (first, second, winner)
    | _ => none
  let [first, second] := deciding.pendingTriggers | none
  let finished ← runActions deciding ([act (.pickTriggerStart payer), act (.pickTrigger first.id),
    act (.pickTrigger second.id)] ++ passSeats seats ++ passSeats seats)
  return winners == [(payer, opponent, some opponent), (payer, across, some payer), (payer, last, none)] &&
    (finished.zone (.player payer .hand)).length == 1 && (finished.zone (.player opponent .hand)).length == 1 &&
    (finished.zone (.player across .hand)).isEmpty && (finished.zone (.player last .hand)).isEmpty

private def passToNextTurn (previous : Nat) : Nat → GameState → Option GameState
  | 0, _ => none
  | fuel + 1, s =>
    if s.turn > previous then some s else do
      let answer ← match s.pending.head? with
        | some (.priority p _) => some (⟨.player p, .pass⟩ : Action)
        | some (.chooseArsenal p) => some (⟨.player p, .arsenalSkip⟩ : Action)
        | _ => none
      let next ← (step 128 s answer).toOption
      passToNextTurn previous fuel next.1

private def bonusTurn : Option Bool := do
  let across : PlayerId := ⟨2⟩
  let last : PlayerId := ⟨3⟩
  let seats := [payer, opponent, across, last]
  let s ← seats.foldlM (fun state player => (placeCard state player .hero MPG.SMP_003).map Prod.fst) (board seats)
  let (s, attack) ← placeInHand s payer strike
  let (s, _) ← placeCard s opponent .deck strike
  let (opened, _) ← stackEvent (s.setLife across 5) [MPG.SMP_010, MPG.SMP_011]
    [.endPhaseStart payer, .beginTurn]
  let regular := validAttackRecipient opened payer (.hero across) (some attack)
  let ready ← runActions opened (passSeats seats)
  let flexible := validAttackRecipient ready payer (.hero across) (some attack)
  let attacking ← runActions ready ([act (.playCard attack), act (.pickHeroTarget across)] ++
    passSeats seats ++ passSeats seats)
  let waiting ← runActions attacking ([⟨.player across, .defendDone⟩] ++ passSeats seats ++ passSeats seats)
  let [lethal] := waiting.pendingTriggers | none
  let scheduled ← runActions waiting ([act (.pickTriggerStart payer), act (.pickTrigger lethal.id)] ++
    passSeats [payer, opponent, last])
  let next ← passToNextTurn ready.turn 24 scheduled
  return !regular && flexible && scheduled.lifeOf across ≤ 0 && !scheduled.turnOrder.contains across &&
    next.turn == ready.turn + 1 && next.active == some payer &&
    (next.zone .stack).any (fun id => (next.cardDefOf? id).any (·.id == MPG.SMP_011.id)) &&
    !(next.activeEffects.any (fun effect => match effect.op with
      | .scheduledExtraTurn | .extraTurnOnLethalDamage _ => true
      | _ => false)) &&
    (next.zone (.player opponent .hand)).isEmpty &&
    (next.zone (.player opponent .deck)).length == 1

#guard palaceEvents.all CardDef.wfBool && MPG.SMP_003.wfBool
#guard openGame == some true
#guard jackpot == some true
#guard comeback false == some true
#guard comeback true == some true
#guard benefactor == some true
#guard kox false == some true
#guard kox true == some true
#guard applause == some true
#guard bonusTurn == some true

end FabTest.SmashPalaceEvents
