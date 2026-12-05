module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.Dishonor

open Fab FabCards FabTest.CruSimulationFixtures

private def dishonor := OUT.OUT_051_B

private def preceding (name : String) : CardDef := {
  id := ⟨"Dishonor fixture " ++ name⟩
  front := {
    name, types := [.action], subtypes := [.attack], power := some 1,
    cost := some { actionPoints := 1 }, keywords := [.goAgain] } }

private def hero : CardDef := {
  id := ⟨"Dishonor fixture hero"⟩
  front := {
    name := "Fixture Hero", types := [.hero], life := some 30,
    abilities := [.activated .instant false {} [] none false { body := .prim (.gainLife .controller (.const 1)) }] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def done : Action := ⟨.player opponent, .defendDone⟩

private def playEarlier (s : GameState) (name : String) : Option GameState := do
  let (s, id) ← placeInHand s payer (preceding name)
  runActions s (act (.playCard id) :: passBoth ++ passBoth ++ [done] ++ passBoth ++ passBoth ++ passBoth)

private def scenario (names : List String) (removeFirst : Bool) (power : Int) (loseAbilities : Bool) : Option Bool := do
  let base : GameState := {
    config := .ccDuel, cards := ⟨[dishonor, hero] ++ names.map preceding⟩, active := some payer,
    turn := 3, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((base.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, attacker) ← placeCard s payer .hero hero
  let (s, defender) ← placeCard s opponent .hero hero
  let prep ← names.foldlM playEarlier s
  let (s, id) ← placeInHand prep payer dishonor
  let attacking ← runActions s (act (.playCard id) :: passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let hit ← runActions attacking (done :: passBoth ++ passBoth)
  let adjusted ← if !removeFirst then some hit else do
    let chain ← hit.combat
    let first ← chain.links.getLast?
    let removed ← first.attack
    (moveObj hit removed (.player payer .graveyard)).map Prod.fst
  let settled ← resolveSingleTrigger adjusted
  let closed := (closeCombatChainStep settled).1
  let later := (closed.expireEffects .thisTurn).expireEffects .untilEndOfNextTurn
  return dishonor.wfBool && linkAttackPower attacking link == power.toNat &&
    (settled.characteristics defender).any (fun current => current.abilitiesLost == loseAbilities) &&
    (later.characteristics defender).any (fun current => current.abilitiesLost == loseAbilities) &&
    (later.characteristics attacker).any (!·.abilitiesLost)

#guard scenario ["Surging Strike", "Descendent Gustwave", "Bonds of Ancestry"] false 4 true == some true
#guard scenario ["Bonds of Ancestry", "Surging Strike", "Descendent Gustwave"] false 2 true == some true
#guard scenario ["Surging Strike", "Bonds of Ancestry"] false 4 false == some true
#guard scenario ["Surging Strike", "Descendent Gustwave", "Bonds of Ancestry"] true 4 false == some true

end FabTest.Dishonor
