module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.BoostPlayTriggers

open Fab FabTest.CruSimulationFixtures

private def blaster := FabCards.DYN.DYN_088
private def bios := FabCards.DYN.DYN_091_R

private def item (cost : Nat) (name : String) : CardDef :=
  { id := ⟨"fixture-boost-item-" ++ name⟩
    front := {
      name, types := [.action], subtypes := [.item], supertypes := [.class_ .mechanologist]
      cost := some { resources := cost, actionPoints := 1 } } }

private def attack : CardDef :=
  { id := ⟨"fixture-boost-play-attack"⟩
    front := {
      name := "Fixture Boost attack", types := [.action], supertypes := [.class_ .mechanologist]
      subtypes := [.attack], power := some 1, cost := some { actionPoints := 1 }, keywords := [.boost] } }

private def high := item 3 "Expensive Fixture"
private def first := item 2 "First Fixture"
private def second := item 1 "Second Fixture"

private def table : GameState :=
  let game : GameState := {
    config := .ccDuel, cards := ⟨[blaster, bios, attack, high, first, second]⟩
    active := some payer, turn := 9, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((game.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 8, resources := 10 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def payAttack (s : GameState) (boost : Bool) : Option GameState := do
  let (s, card) ← placeInHand s payer attack
  runActions s [act (.playCard card), act (.pickMay boost)]

private def openLink (s : GameState) : Option GameState := runActions s (passBoth ++ passBoth)

private def finishLink (s : GameState) : Option GameState :=
  runActions s (other .defendDone :: passBoth ++ passBoth ++ passBoth)

private def usesCounter (s : GameState) (id : ObjId) (n : Nat) : Bool :=
  (s.obj? id).any (fun obj => obj.counterCount .steam == n)

private def hasCard (s : GameState) (zone : ZoneKind) (card : CardDef) : Bool :=
  (s.zone (.player payer zone)).any fun id => (s.cardDefOf? id).any (·.id == card.id)

private def hanabi : Option Bool := do
  let (s, gun) ← placeCard table payer .weapon blaster
  let (s, _) ← placeCard s payer .deck high
  let (s, _) ← placeCard s payer .deck high
  let first ← payAttack s false
  let between ← finishLink (← openLink first)
  let second ← payAttack between true
  let between ← finishLink (← openLink second)
  let third ← payAttack between false
  let loaded ← resolveSingleTrigger third
  let between ← finishLink (← openLink loaded)
  let fourth ← payAttack between false
  let between ← finishLink (← openLink fourth)
  let armed := updateSingleObject between gun (·.addCounterVal .steam 1)
  let paid ← runActions armed [act (.attackWeapon gun)]
  let firing ← openLink paid
  let link ← firing.combat.bind CombatChain.activeLink?
  let (newTurn, _) ← (advance 64 { firing with pending := [.endTurnCleanup payer] } []).toOption
  return blaster.front.wfBool && first.pendingTriggers.isEmpty && second.pendingTriggers.isEmpty &&
    third.pendingTriggers.length == 1 && fourth.pendingTriggers.isEmpty &&
    fourth.boostsThisTurn == [payer] && fourth.boostCardsPlayedThisTurn.length == 4 &&
    usesCounter loaded gun 1 && usesCounter between gun 1 && usesCounter paid gun 0 &&
    !(canAttackWithWeapon between payer gun) && linkHasKeyword firing link .overpower &&
    linkAttackPower firing link == 5 && newTurn.boostCardsPlayedThisTurn.isEmpty

#guard hanabi == some true

private def hasBiosWatch (s : GameState) : Bool :=
  s.delayedTriggers.any fun t =>
    match t.watch with
    | .nextBoostBanishThisTurn turn _ => turn == s.turn
    | _ => false

private def bio : Option Bool := do
  let (s, card) ← placeInHand table payer bios
  let (s, _) ← placeCard s payer .deck second
  let (s, _) ← placeCard s payer .deck first
  let (s, _) ← placeCard s payer .deck high
  let ready ← runActions s (act (.playCard card) :: passBoth)
  let firstPaid ← payAttack ready true
  let firstLink ← openLink firstPaid
  let firstAttack ← firstLink.combat.bind CombatChain.activeLink?
  let between ← finishLink firstLink
  let secondPaid ← payAttack between true
  let recovered ← resolveSingleTrigger secondPaid
  let secondLink ← openLink recovered
  let secondAttack ← secondLink.combat.bind CombatChain.activeLink?
  let between ← finishLink secondLink
  let thirdPaid ← payAttack between true
  return bios.front.wfBool && hasBiosWatch ready && hasBiosWatch firstPaid && !hasBiosWatch secondPaid &&
    firstPaid.pendingTriggers.isEmpty && secondPaid.pendingTriggers.length == 1 &&
    thirdPaid.pendingTriggers.isEmpty && hasCard firstPaid .banished high &&
    hasCard secondPaid .banished first && !hasCard recovered .banished first &&
    hasCard recovered .permanent first && hasCard thirdPaid .banished second &&
    linkAttackPower firstLink firstAttack == 4 && linkAttackPower secondLink secondAttack == 1

#guard bio == some true

end FabTest.BoostPlayTriggers
