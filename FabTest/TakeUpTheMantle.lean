module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.TakeUpTheMantle

open Fab FabCards FabTest.CruSimulationFixtures

private def mantle := HNT.HNT_014_Y
private def attack (name : String) (power : Int) (extra : List KeywordInst := []) : CardDef := {
  id := ⟨name⟩, front := {
    name, types := [.action], subtypes := [.attack], power := some power,
    cost := some { actionPoints := 1 }, keywords := .stealth :: extra } }
private def first := attack "Mantle Original" 2
private def sample := attack "Mantle Copy" 4 [.goAgain]
private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[mantle, first, sample]⟩
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩

private def applies (marked accept : Bool) : Option Bool := do
  let (s, original) ← placeInHand board payer first
  let (s, reaction) ← placeInHand s payer mantle
  let (s, face) ← placeCard s payer .graveyard sample
  let attacking ← runActions s (act (.playCard original) :: passBoth ++ passBoth)
  let reacting ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth)
  let link ← reacting.combat.bind CombatChain.activeLink?
  let target ← link.attack
  let ready ← runActions reacting [act (.playCard reaction), act (.pickObjectTarget target)]
  let modified := { ready with markedPlayers := if marked then [opponent] else [] }
  let offered ← runActions modified passBoth
  let picks := if accept then [act (.pickShuffleCard (some face)), act (.pickShuffleCard none)]
    else [act (.pickShuffleCard none)]
  let after ← if marked then runActions offered picks else some offered
  let current ← after.combat.bind CombatChain.activeLink?
  let copied := marked && accept
  let expected := if copied then 7 else if marked then 5 else 4
  return mantle.wfBool && linkAttackPower after current == expected &&
    (after.characteristics target).any (fun chars => chars.name == (if copied then sample.front.name else first.front.name)) &&
    linkHasKeyword after current .goAgain == copied &&
    (after.zone (.player payer .banished)).length == (if copied then 1 else 0)

#guard applies false false == some true
#guard applies true false == some true
#guard applies true true == some true

end FabTest.TakeUpTheMantle
