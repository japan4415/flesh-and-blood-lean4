module

import FabCards.HVY
import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.PublicCountEffectSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def plain : CardDef :=
  { id := ⟨"Count effect fixture"⟩
    front := {
      name := "Count effect fixture", types := [.action], subtypes := [.attack],
      cost := some { actionPoints := 1 }, power := some 7, defense := some 2 } }

private def board (cards : List CardDef) (n : Nat := 2) : GameState :=
  let config := if n == 2 then GameConfig.ccDuel else { format := .upf, mode := .upf n }
  let order := allPlayers n
  let initial : GameState := {
    config, cards := ⟨plain :: cards⟩, turn := 7, active := some payer, turnOrder := order,
    phase := .actionPhase, pending := [.priority payer 0] }
  let alive := order.foldl (fun state player => state.setLife player 26) initial
  (alive.setPool payer { resources := 10, actionPoints := 3 }).setPool opponent { resources := 3 }

private def attack (s : GameState) (card : CardDef) : Option GameState := do
  let (inHand, id) ← placeInHand s payer card
  runActions inHand (⟨.player payer, .playCard id⟩ :: passBoth)

private def trigger (s : GameState) (controller : PlayerId) : Option GameState := do
  let [trig] := s.pendingTriggers | none
  let passes := s.turnOrder.map (fun player => Action.mk (.player player) .pass)
  runActions s ([⟨.player payer, .pickTriggerStart controller⟩,
    ⟨.player controller, .pickTrigger trig.id⟩] ++ passes)

private def finalAct : Option Bool := do
  let card := TCC.TCC_057_R
  let (s, _) ← placeCard (board [card]) payer .pitch plain
  let (s, _) ← placeCard s opponent .pitch plain
  let (s, _) ← placeCard s opponent .pitch plain
  let pending ← attack s card
  let resolved ← trigger pending payer
  let link ← resolved.combat.bind CombatChain.activeLink?
  return linkAttackPower resolved link == clampNonNeg (card.front.power.getD 0) + 6

#guard finalAct == some true

private def crowd (card : CardDef) (heroes : Nat) (paid : Bool) : Option Bool := do
  let (s, physical) ← addObject (board [card] heroes) .combatChain {
    kind := .card ⟨0⟩ plain.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let (s, guardCard) ← placeInHand s opponent card
  let link : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent, attack := some physical,
    attackLki := captureLki s physical payer }
  let defending := { s with
    combat := some { step := .defend, links := [link] }, pending := [.defendPick opponent] }
  let pending ← runActions defending [⟨.player opponent, .defendCard guardCard⟩, ⟨.player opponent, .defendDone⟩]
  let offered ← trigger pending opponent
  let resolved ← runActions offered [⟨.player opponent, .pickMay paid⟩]
  let updated ← resolved.combat.bind CombatChain.activeLink?
  return linkTotalDefense resolved updated ==
    clampNonNeg (card.front.defense.getD 0) + (if paid then heroes - 1 else 0) &&
    (resolved.poolOf opponent).resources == (if paid then 0 else 3)

#guard [TCC.TCC_060_R, TCC.TCC_063_Y, TCC.TCC_076_B].all fun card =>
  crowd card 2 true == some true && crowd card 4 true == some true &&
  crowd card 4 false == some true

private def tenacity (remove : Bool) : Option Bool := do
  let card := HVY.HVY_211_Y
  let opened ← attack (board [card]) plain
  let blocking ← runActions opened passBoth
  let (s, first) ← placeInHand blocking opponent plain
  let (s, second) ← placeInHand s opponent plain
  let defended ← runActions s [⟨.player opponent, .defendCard first⟩, ⟨.player opponent, .defendCard second⟩]
  let older ← defended.combat.bind CombatChain.activeLink?
  let id ← older.defending.head?
  let notClosed ← runActions defended
    (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))
  let state ← if remove then (moveObj notClosed id (.player opponent .graveyard) .top false).map Prod.fst
    else some notClosed
  let opening ← attack state card
  let resolved ← trigger opening payer
  let link ← resolved.combat.bind CombatChain.activeLink?
  return link.linkId.n == 2 && linkAttackPower resolved link ==
    clampNonNeg (card.front.power.getD 0) + (if remove then 1 else 2)

#guard tenacity false == some true
#guard tenacity true == some true

end FabTest.PublicCountEffectSimulations
