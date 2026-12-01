module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.NamedArenaConditionSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def presence (name : String) (types : List CardType) : CardDef :=
  { id := ⟨name⟩, front := { name, types } }

private def ally : CardDef :=
  presence "Blasmophet, the Insatiable Hunger" [.action]

private def hero : CardDef :=
  presence "Blasmophet, Levia Consumed" [.demiHero]

private def unrelated : CardDef :=
  presence "Blasmophet's Retinue" [.action]

private def attack : CardDef :=
  { id := ⟨"named-arena-attack-fixture"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack]
      cost := some { actionPoints := 1 }, power := some 3 } }

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, ally, hero, unrelated, attack]⟩, active := some payer, turn := 5
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 5, resources := 10 }

private def consuming (card : CardDef) (power : Nat) (goAgain : Bool) : Option Bool := do
  let (s, id) ← placeInHand (board card) payer card
  let (enemy, _) ← placeCard s opponent .permanent ally
  let (interested, _) ← placeCard enemy payer .permanent unrelated
  let (controlling, _) ← placeCard interested payer .hero hero
  let canPlay := fun state => canPlayCard state payer id
  let acted ← runActions interested (⟨.player payer, .activateAbility id 0⟩ :: passBoth)
  let (ready, following) ← placeInHand acted payer attack
  let next ← runActions ready (⟨.player payer, .playCard following⟩ :: passBoth)
  let link ← next.combat.bind CombatChain.activeLink?
  let [banished] := next.zone (.player payer .banished) | none
  return !canPlay s && !canPlay enemy && !canPlay interested && canPlay controlling &&
    (next.cardDefOf? banished).any (·.id == card.id) &&
    linkAttackPower next link == 3 + power && linkHasKeyword next link .goAgain == goAgain

private def boon : Option Bool := do
  let card := IAR.IAR_035_B
  let (s, deckCard) ← placeCard (board card) payer .deck card
  let (s, handCard) ← placeInHand s payer card
  let (enemy, _) ← placeCard s opponent .permanent ally
  let (controlled, located) ← placeCard enemy payer .permanent ally
  let (left, _) ← moveObj controlled located (.player payer .graveyard) .top false
  let power (state : GameState) (id : ObjId) := (state.characteristics id).bind (·.basePower)
  return power enemy deckCard == some 0 && power enemy handCard == some 0 &&
    power controlled deckCard == some 6 && power controlled handCard == some 6 &&
    power left deckCard == some 0 && power left handCard == some 0

#guard consuming IAR.IAR_009_Y 0 true == some true
#guard consuming IAR.IAR_010_Y 2 false == some true
#guard boon == some true

end FabTest.NamedArenaConditionSimulations
