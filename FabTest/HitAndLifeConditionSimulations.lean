module

import FabCards.HVY
import FabCards.DTD
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.DTD
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.HitAndLifeConditionSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.HVY FabCards.DTD FabCards.ROS

private def filler (name : String) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action] } }

private def space : CardDef :=
  { id := ⟨"Hit test extra arsenal"⟩
    front :=
      { name := "Hit test extra arsenal", types := [.equipment], subtypes := [.head]
        abilities := [.static_ none .self_ .extraArsenalWithFaceUpCard] } }

private def first := filler "First hit fixture card"
private def second := filler "Second hit fixture card"

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [first, second, space]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 12 }

private def withPower (s : GameState) (bonus : Int) : GameState :=
  { s with combat := s.combat.map fun chain =>
      chain.updateActiveLink fun link => { link with powerBonus := bonus } }

private def hitScenario (source : CardDef) (arsenal : Bool) (duringHit atResolution : Int)
    (leave : Bool := false) : Option Bool := do
  let (s, cast) ← placeInHand (board [source]) payer source
  let zone := if arsenal then ZoneKind.arsenal else .hand
  let (s, card) ← placeCard s opponent zone first
  let (s, spare) ← placeCard s opponent zone second
  let (s, _) ← placeCard s opponent .head space
  let prepared := if arsenal then updateSingleObject s card (fun obj => { obj with faceDown := true }) else s
  let defending ← runActions prepared (⟨.player payer, .playCard cast⟩ :: passBoth ++ passBoth)
  let hits ← runActions (withPower defending duringHit)
    (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let [trigger] := hits.pendingTriggers | none
  let stacked ← runActions hits [
    ⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  let live := withPower stacked atResolution
  let link ← live.combat.bind CombatChain.activeLink?
  let attack ← link.attack
  let modified := if leave then
    let (moved, events) := destroyObject live attack
    queueRuleEventTriggers moved events (before := some live)
    else live
  let effect ← runActions modified passBoth
  let resolves : Bool := decide (atResolution > 0)
  let settled ← if !resolves then some effect
    else if arsenal then do
      let .chooseModal player _ _ _ options :: _ := effect.pending | none
      if player != payer || options.length != 2 then none else
      let idx ← options.idxOf? (.prim (.destroy (.declared card)))
      runActions effect [⟨.player payer, .pickMode idx⟩]
    else runActions effect [⟨.player opponent, .pickDiscardCard card⟩]
  return trigger.attackPowerCheck == some (attack, decide (duringHit > 0)) &&
    (settled.locate card).isNone == resolves && (settled.locate spare).isSome &&
    (settled.zone (.player opponent .graveyard)).length == (if resolves then 1 else 0)

#guard [HVY_071_R, HVY_072_Y, HVY_073_B].all fun card =>
  hitScenario card true 0 2 == some true && hitScenario card true 2 0 == some true
#guard [HVY_074_R, HVY_075_Y, HVY_076_B].all fun card =>
  hitScenario card false 0 2 == some true && hitScenario card false 2 0 == some true
#guard hitScenario HVY_071_R true 0 2 true == some true
#guard hitScenario HVY_074_R false 2 0 true == some true

private def blessing (source : CardDef) (life : Int) : Option Bool := do
  let initial := board [source]
  let offTurn := { initial with active := some opponent, pending := [.priority payer 0] }
  let (s, cast) ← placeInHand offTurn payer source
  let (s, offering) ← placeInHand s payer first
  let (s, unrelated) ← placeInHand s opponent second
  let (opponentOnly, _) ← moveObj s unrelated (.player opponent .soul)
  let (prepared, _) ← moveObj opponentOnly offering (.player payer .soul)
  let normal : Action := ⟨.player payer, .playCard cast⟩
  let now : Action := ⟨.player payer, .playCard cast true⟩
  let onStack ← runActions prepared [now]
  let resolved ← runActions onStack passBoth
  return !(legalActions s).contains now && !(legalActions opponentOnly).contains now &&
    (legalActions prepared).contains now && !(legalActions prepared).contains normal &&
    (resolved.poolOf payer).actionPoints == 3 && (resolved.poolOf payer).resources == 11 &&
    resolved.lifeOf payer == 30 + life

#guard [(DTD_085_R, 3), (DTD_086_Y, 2), (DTD_087_B, 1)].all fun (card, life) =>
  blessing card life == some true

private def polarity (source : CardDef) (reward : Int) (damage : ArcaneDamage) : Option Bool := do
  let (s, cast) ← placeInHand (board [source]) payer source
  let casting ← runActions s [⟨.player payer, .playCard cast⟩]
  let attacked := { casting with arcaneDamageThisTurn := [damage] }
  let resolved ← runActions attacked passBoth
  return resolved.lifeOf payer == 30 + reward

private def received : ArcaneDamage :=
  { controller := opponent, source := ⟨99⟩, target := payer, amount := 1 }

#guard [(ROS_231_R, 4), (ROS_232_Y, 3), (ROS_233_B, 2)].all fun (card, life) =>
  polarity card life received == some true &&
  polarity card 1 { received with amount := 0 } == some true &&
  polarity card 1 { received with target := opponent } == some true &&
  polarity card 1 { received with permanentTarget := some ⟨2⟩ } == some true

end FabTest.HitAndLifeConditionSimulations
