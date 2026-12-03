module

import FabCards.DYN
import FabCards.HVY
import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabCards.HVY
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.WagerBonuses

open Fab FabCards FabTest.CruSimulationFixtures

private def gold := DYN.DYN_243

private def doubleWager : CardDef :=
  let wager := Effect.prim (.wager .self_ (.tokens [gold.id]))
  { id := ⟨"fixture-wager-bonus-attack"⟩
    front := {
      name := "Fixture double wager", types := [.action], subtypes := [.attack]
      keywords := [.goAgain], cost := some { actionPoints := 1 }, power := some 3
      abilities := [.triggered .onAttackHero false none none { body := .seqL [wager, wager] }] } }

private def wall : CardDef :=
  { id := ⟨"fixture-wager-bonus-wall"⟩
    front := { name := "Fixture wager wall", types := [.block], defense := some 20 } }

private def initial (extra : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨extra ++ [doubleWager, wall, gold]⟩
    active := some payer, turnOrder := [payer, opponent], turn := 6, phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 6 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def play (s : GameState) (card : CardDef) : Option GameState := do
  let (held, id) ← placeInHand s payer card
  runActions held (act (.playCard id) :: passBoth)

private def enter (s : GameState) : Option GameState := do
  let attacking ← play s doubleWager
  resolveSingleTrigger attacking

private def raise (card : CardDef) (bonus : Nat) : Option Bool := do
  let enhanced ← play (initial [card]) card
  let started ← enter enhanced
  let link ← started.combat.bind CombatChain.activeLink?
  let opened ← runActions started passBoth
  let damage ← runActions opened (other .defendDone :: passBoth ++ passBoth)
  let stacked ← runActions damage (act (.pickTriggerStart payer) ::
    damage.pendingTriggers.map (fun trigger => act (.pickTrigger trigger.id)))
  let awarded ← runActions stacked (passBoth ++ passBoth ++ passBoth)
  let next ← enter awarded
  let nextLink ← next.combat.bind CombatChain.activeLink?
  return card.front.wfBool && link.pendingWagers.length == 2 &&
    linkAttackPower started link == 3 + bonus && started.activeEffects.isEmpty &&
    linkAttackPower next nextLink == 3 && nextLink.pendingWagers.length == 2

#guard [(MPW.MPW_099_R, 4), (MPW.MPW_100_Y, 3), (MPW.MPW_101_B, 2)].all fun (card, bonus) =>
  raise card bonus == some true

private def olympia (hero : CardDef) (hits : Bool) : Option Bool := do
  let (s, _) ← placeCard (initial [hero]) payer .hero hero
  let started ← enter s
  let opened ← runActions started passBoth
  let guarded ← if hits then some opened else do
    let (ready, defend) ← placeInHand opened opponent wall
    runActions ready [other (.defendCard defend)]
  let damage ← runActions guarded (other .defendDone :: passBoth ++ passBoth)
  let stacked ← runActions damage (act (.pickTriggerStart payer) ::
    damage.pendingTriggers.map (fun trigger => act (.pickTrigger trigger.id)))
  let first ← runActions stacked passBoth
  let afterHero ← if hits then resolveSingleTrigger first else some first
  let done ← runActions afterHero passBoth
  return hero.front.wfBool && damage.pendingTriggers.length == 2 &&
    first.pendingTriggers.length == (if hits then 1 else 0) &&
    done.pendingTriggers.isEmpty && done.attacksWithWagerWinThisTurn.length == (if hits then 1 else 0) &&
    done.controlledGoldCount payer == (if hits then 3 else 0) &&
    done.controlledGoldCount opponent == (if hits then 0 else 2)

#guard [HVY.HVY_092, HVY.HVY_093].all fun hero =>
  olympia hero false == some true && olympia hero true == some true

end FabTest.WagerBonuses
