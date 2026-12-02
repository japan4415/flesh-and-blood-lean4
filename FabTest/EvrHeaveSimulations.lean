module

import FabTest.CruSimulationFixtures
import FabCards.EVR
import FabCards.MPG
import FabCards.ELE
meta import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.MPG
meta import FabCards.ELE

/-! # Hidden Heave triggers and arsenal payment -/

namespace FabTest.EvrHeaveSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) (resources : Nat := 0) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 35).setLife opponent 35).setPool payer { resources, actionPoints := 1 }

private inductive Funding where
  | pool | pitch | unavailable
  deriving BEq

private inductive Slots where
  | empty | full | horizon
  deriving BEq

private def pick (id : Option ObjId) : Action :=
  ⟨.player payer, .pickShuffleCard id⟩

private def heaveScenario (card : CardDef) (cost : Nat) (funding : Funding) (slots : Slots)
    (declare accept : Bool) : Option Bool := do
  let surge := FabCards.WTR.WTR_075
  let horizon := FabCards.ELE.ELE_213
  let material : CardDef :=
    { id := ⟨"simulation-resource-paying-for-heave"⟩
      front := { name := "Test resource separate from the card with Heave", types := [.action], pitch := some 3 } }
  let arsenal := Zone.player payer .arsenal
  let hand := Zone.player payer .hand
  let start := board [card, surge, material, horizon] (if funding == .pool then cost else 0)
  let equipped ← if slots == .horizon then (placeCard start payer .head horizon).map Prod.fst else some start
  let placed ← if slots == .empty then some equipped else (placeCard equipped payer .arsenal material).map Prod.fst
  let (held, source) ← placeInHand placed payer card
  let (ready, possiblePitch) ← if funding == .pitch then do
      let (ready, resource) ← placeInHand held payer material
      some (ready, some resource)
    else some (held, none)
  let (offered, _) ← (advance 64 { ready with pending := [.endPhaseStart payer] } []).toOption
  if slots == .full then
    return !(legalActions offered).contains (pick (some source)) && offered.locate source == some hand
  let .chooseShuffleCards owner _ [candidate] [] false (some choice) :: _ := offered.pending | none
  let selection ← if declare then runActions offered [pick (some source)] else some offered
  let (announced, events) ← (step 64 selection (pick none)).toOption
  let declarationOk := owner == payer && candidate == source && choice.declareHeave
  if !declare then
    return declarationOk && events.isEmpty && announced.locate source == some hand && announced.pendingTriggers.isEmpty
  let [trigger] ← some announced.pendingTriggers | none
  let deciding ← runActions announced [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  let pay : Action := ⟨.player payer, .pickMay true⟩
  let decline : Action := ⟨.player payer, .pickMay false⟩
  let available := funding != .unavailable
  let willPay := available && accept
  let (answered, paymentEvents) ← (step 64 deciding (if willPay then pay else decline)).toOption
  let readyToPitch := (legalActions answered).contains ⟨.player payer, .pitchCard source⟩
  let (finished, placeEvents) ← if willPay && funding == .pitch then do
      let resource ← possiblePitch
      (step 64 answered ⟨.player payer, .pitchCard resource⟩).toOption
    else some (answered, [])
  let moved := (paymentEvents ++ placeEvents).findSome? fun
    | .moved old current origin destination =>
      if old == source && origin == hand && destination == arsenal then some current else none
    | _ => none
  return declarationOk && events == [.madePublic payer source card.id] && trigger.source == source &&
    (legalActions deciding).contains pay == available && !readyToPitch &&
    moved.isSome == willPay && (finished.locate source == some hand) == !willPay &&
    (finished.zone (.player payer .permanent)).length == (if willPay then cost else 0) &&
    moved.all (fun id => (finished.obj? id).any (!·.faceDown)) &&
    (finished.zone arsenal).length == (if slots == .horizon then 1 else 0) + (if willPay then 1 else 0)

#guard [FabCards.EVR.EVR_024_R, FabCards.EVR.EVR_025_Y, FabCards.EVR.EVR_026_B, FabCards.EVR.EVR_021_R].all
  (fun card => [Funding.pool, .pitch, .unavailable].all fun funding =>
    [true, false].all fun accept => heaveScenario card 3 funding .empty true accept == some true)

#guard [FabCards.MPG.MPG_082_R, FabCards.MPG.MPG_083_Y, FabCards.MPG.MPG_084_B,
  FabCards.MPG.MPG_091_R, FabCards.MPG.MPG_092_Y, FabCards.MPG.MPG_093_B].all
  (fun card => heaveScenario card 2 .pitch .horizon true true == some true)

#guard heaveScenario FabCards.EVR.EVR_024_R 3 .pool .full true true == some true
#guard heaveScenario FabCards.EVR.EVR_024_R 3 .pool .empty false true == some true

private def pulverizeScenario (hit : Bool) : Option Bool := do
  let pulverize := FabCards.EVR.EVR_021_R
  let counterattack : CardDef :=
    { id := ⟨"simulation-pulverize-counterattack"⟩
      front := { name := "Test attack after Pulverize", types := [.action], subtypes := [.attack]
                 power := some 5, defense := some 15, cost := some { actionPoints := 1 } } }
  let (held, attack) ← placeInHand (board [pulverize, counterattack] 10) payer pulverize
  let (ready, block) ← placeInHand held opponent counterattack
  let defending ← runActions ready (⟨.player payer, .playCard attack⟩ :: (passBoth ++ passBoth))
  let defenses := if hit then [] else [⟨.player opponent, .defendCard block⟩]
  let dealt ← runActions defending (defenses ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let processed ← if hit then resolveSingleTrigger dealt else some dealt
  let closed ← runActions processed (passBoth ++ passBoth)
  let (withFirst, first) ← placeInHand closed opponent counterattack
  let (withSecond, second) ← placeInHand withFirst opponent counterattack
  let (next, _) ← (advance 64 { withSecond with
    turn := withSecond.turn + 1, active := some opponent, phase := .startPhase
    pending := [.startPhaseWork opponent, .actionPhaseStart opponent] } []).toOption
  let opposingPasses := passBoth.reverse
  let firstAttack ← runActions (next.setPool opponent { actionPoints := 2 })
    (⟨.player opponent, .playCard first⟩ :: (opposingPasses ++ opposingPasses))
  let firstLink ← firstAttack.combat.bind CombatChain.activeLink?
  let between ← runActions firstAttack (⟨.player payer, .defendDone⟩ ::
    (opposingPasses ++ opposingPasses ++ opposingPasses))
  let secondAttack ← runActions between
    (⟨.player opponent, .playCard second⟩ :: (opposingPasses ++ opposingPasses))
  let secondLink ← secondAttack.combat.bind CombatChain.activeLink?
  return dealt.pendingTriggers.length == (if hit then 1 else 0) &&
    linkAttackPower firstAttack firstLink == (if hit then 1 else 5) &&
    linkAttackPower secondAttack secondLink == 5

#guard [true, false].all (fun hit => pulverizeScenario hit == some true)

end FabTest.EvrHeaveSimulations
