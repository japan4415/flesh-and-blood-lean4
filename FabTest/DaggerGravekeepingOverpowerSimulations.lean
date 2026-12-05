module

import FabCards.HNT
import FabCards.HVY
import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.HVY
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.DaggerGravekeepingOverpowerSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.HNT FabCards.HVY FabCards.MST

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 4, active := some payer,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 2, resources := 8 }

private def blocker : CardDef :=
  { id := ⟨"Guard test attack"⟩
    front :=
      { name := "Guard test attack", types := [.action], subtypes := [.attack]
        power := some 3, defense := some 9, cost := some { actionPoints := 1 } } }

private def enterDefense (s : GameState) (action : ActionKind) : Option GameState :=
  runActions s (⟨.player payer, action⟩ :: (passBoth ++ passBoth))

private def daggerReactionScenario (card : CardDef) (bonus : Nat) (marks dagger block : Bool) : Option Bool := do
  let weapon := if dagger then FabCards.WTR.WTR_078 else FabCards.WTR.WTR_040
  let (s, blade) ← placeCard (board [weapon, card, blocker]) payer .weapon weapon
  let (s, guard) ← placeInHand s opponent blocker
  let (s, id) ← placeInHand s payer card
  let attacking ← enterDefense s (.attackWeapon blade)
  let defending ← if block then runActions attacking [⟨.player opponent, .defendCard guard⟩] else some attacking
  let ready ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let play : Action := ⟨.player payer, .playCard id⟩
  if !dagger then return !(legalActions ready).contains play
  let boosted ← runActions ready (play :: passBoth)
  let link ← boosted.combat.bind CombatChain.activeLink?
  let hit ← runActions boosted passBoth
  let done ← if marks && !block then resolveSingleTrigger hit else some hit
  return linkAttackPower boosted link == (weapon.front.power.getD 0).toNat + bonus &&
    isPlayerMarked done opponent == (marks && !block) && !isPlayerMarked done payer &&
    done.pendingTriggers.isEmpty

#guard [(HNT_205_R, 3, false), (HNT_206_Y, 2, false), (HNT_207_B, 1, false),
    (HNT_208_R, 3, true), (HNT_209_Y, 2, true), (HNT_210_B, 1, true)].all
    fun (card, power, mark) => [false, true].all fun dagger => [false, true].all fun block =>
      daggerReactionScenario card power mark dagger block == some true

private def placeHidden (s : GameState) (p : PlayerId) (zone : ZoneKind) :
    Option (GameState × ObjId) := do
  let (s, id) ← placeCard s p zone blocker
  return (updateSingleObject s id fun card => { card with faceDown := true }, id)

private def availableBanishedCards (s : GameState) (p : PlayerId) : List ObjId :=
  (s.zone (.player p .banished)).filter fun id =>
    (s.obj? id).any (!·.faceDown) && (s.cardDefOf? id).any (·.id == blocker.id)

private def funnel (card : CardDef) (marked blocked : Bool) : Option Bool := do
  let initial := board [card, blocker]
  let s := if marked then markPlayer initial opponent else initial
  let (s, attack) ← placeInHand s payer card
  let (s, guard) ← placeInHand s opponent blocker
  let (s, hidden) ← placeHidden s opponent .arsenal
  let defending ← enterDefense s (.playCard attack)
  let ready ← if blocked then runActions defending [⟨.player opponent, .defendCard guard⟩] else some defending
  let hit ← runActions ready (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let done ← if marked && !blocked then resolveSingleTrigger hit else some hit
  let banished := marked && !blocked
  return (done.locate hidden).isNone == banished &&
    (availableBanishedCards done opponent).length == (if banished then 1 else 0) &&
    done.pendingTriggers.isEmpty

#guard [HNT_035_R, HNT_036_Y, HNT_037_B].all fun card =>
  [false, true].all fun marked => [false, true].all fun blocked => funnel card marked blocked == some true

private def gravekeepingScenario (card : CardDef) (hidden accept : Bool) : Option Bool := do
  let (s, attack) ← placeInHand (board [card, blocker]) payer card
  let (s, mine) ← placeCard s payer .graveyard blocker
  let (s, theirs) ←
    if hidden then placeHidden s opponent .graveyard else placeCard s opponent .graveyard blocker
  let cast ← runActions s (⟨.player payer, .playCard attack⟩ :: passBoth)
  let offered ← resolveSingleTrigger cast
  let choose (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let legal := legalActions offered
  if hidden then
    return !(legal.contains (choose (some theirs))) && !(legal.contains (choose (some mine))) &&
      (offered.obj? theirs).any (·.faceDown) && (availableBanishedCards offered opponent).isEmpty
  let done ← runActions offered (if accept then [choose (some theirs), choose none] else [choose none])
  return legal.contains (choose (some theirs)) && !(legal.contains (choose (some mine))) &&
    (done.locate theirs).isNone == accept && (done.locate mine).isSome &&
    (availableBanishedCards done opponent).length == (if accept then 1 else 0)

#guard [MST_200_R, MST_201_Y, MST_202_B].all fun card =>
  [false, true].all fun hidden => [false, true].all fun accept => gravekeepingScenario card hidden accept == some true

private def overTheTopScenario (card : CardDef) (bonus : Int) : Option Bool := do
  let (s, attack) ← placeInHand (board [card, blocker]) payer card
  let (s, first) ← placeInHand s opponent blocker
  let (s, second) ← placeInHand s opponent blocker
  let fighting ← enterDefense s (.playCard attack)
  let link ← fighting.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let modified := applyChainLinkMod fighting payer source [] .self_ (.addPower (.const bonus)) .thisChainLink
  let blocked ← runActions modified [⟨.player opponent, .defendCard first⟩]
  let active ← blocked.combat.bind CombatChain.activeLink?
  return !linkHasKeyword fighting link .overpower &&
    linkHasKeyword blocked active .overpower == (bonus > 0) &&
    canDefendWith blocked active opponent second == (bonus ≤ 0)

#guard [HVY_065_R, HVY_066_Y, HVY_067_B].all fun card =>
  [-1, 0, 1].all fun bonus => overTheTopScenario card bonus == some true

end FabTest.DaggerGravekeepingOverpowerSimulations
