module

import FabTest.CruSimulationFixtures
import FabCards.ThroughEvr
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughEvr

namespace FabTest.EvrNinjaSimulations

open Fab FabTest.CruSimulationFixtures

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def begin (state : GameState) (card : ObjId) : Option GameState :=
  runActions state (play card :: (passBoth ++ passBoth))

private def attack (name : String) (power : Int) (goAgain : Bool) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], cost := some { actionPoints := 1 },
               power := some power, defense := some 3, keywords := if goAgain then [.goAgain] else [] } }

private def damage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

-- EVR044–EVR046 require a hit and a qualifying attack on the same combat chain.
private def tailwind (id : CardId) (power : Int) (miss closeChain skip : Bool) : Option Bool := do
  let source ← FabCards.throughEvrDB.find? id
  let heavy := attack "Test attack above the printed-power limit" 3 true
  let light := attack "Test attack meeting the printed-power limit" 2 false
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[source, heavy, light]⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let board := ((initial.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (holding, first) ← placeInHand board payer source
  let (withHeavy, nextHeavy) ← placeInHand holding payer heavy
  let (withLight, nextLight) ← placeInHand withHeavy payer light
  let (ready, block) ← placeInHand withLight opponent heavy
  let incoming ← begin ready first
  let blocked ← if miss then runActions incoming [⟨.player opponent, .defendCard block⟩] else some incoming
  let dealt ← damage blocked
  let armed ← if miss then some dealt else do
    let [trigger] ← some dealt.pendingTriggers | none
    runActions dealt
      ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let window ← runActions armed passBoth
  let afterHeavy ← if skip then do
    let later ← begin window nextHeavy
    let settled ← damage later
    runActions settled passBoth
    else some window
  let prepared ← if closeChain then runActions afterHeavy passBoth else some afterHeavy
  let final ← begin prepared nextLight
  let link ← final.combat.bind CombatChain.activeLink?
  let active := !miss && !closeChain
  return dealt.lifeOf opponent == (if miss then 30 else 30 - power) &&
    (armed.activeEffects.length == (if miss then 0 else 1)) &&
    (afterHeavy.activeEffects.length == (if miss then 0 else 1)) &&
    linkAttackPower final link == 2 && linkHasKeyword final link .goAgain == active &&
    final.activeEffects.isEmpty

#guard [(⟨"EVR_044_R"⟩, 3), (⟨"EVR_045_Y"⟩, 2), (⟨"EVR_046_B"⟩, 1)].all fun (id, power) =>
  [true, false].all fun miss => [true, false].all fun closeChain => [true, false].all fun skip =>
    tailwind id power miss closeChain skip == some true

end FabTest.EvrNinjaSimulations
