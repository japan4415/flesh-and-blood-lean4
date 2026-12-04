module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.RosettaChoiceCards

open Fab FabCards FabTest.CruSimulationFixtures

private def flash := ROS.ROS_072
private def splatter := ROS.ROS_243_R

private def lightning : CardDef := {
  id := ⟨"Rosetta choice Lightning"⟩
  front := { name := "Fixture Lightning", types := [.instant], supertypes := [.talent .lightning] } }

private def aura : CardDef := {
  id := ⟨"Rosetta choice aura"⟩
  front := { name := "Fixture Aura", types := [.action], subtypes := [.aura] } }

private def board : GameState :=
  let base : GameState := {
    config := .ccDuel, cards := ⟨[flash, splatter, lightning, aura]⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((base.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 2 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def flashScenario (discard : Bool) : Option Bool := do
  let (s, helmet) ← placeCard board opponent .head flash
  let (s, owned) ← placeCard s opponent .permanent aura
  let (s, enemy) ← placeCard s payer .permanent aura
  let (s, discardId) ← placeInHand s opponent lightning
  let (s, ineligible) ← placeInHand s opponent aura
  let (s, attack) ← placeInHand s payer splatter
  let starting ← runActions s (act (.playCard attack) :: passBoth ++ passBoth)
  let blocking ← runActions starting [defend (.defendCard helmet), defend .defendDone]
  let offered ← resolveSingleTrigger blocking
  let decision ← runActions offered [defend (.pickMay discard)]
  let result ← if discard then runActions decision [defend (.pickDiscardCard discardId)] else some decision
  return (result.zone (.player opponent .permanent)).contains owned == !discard &&
    (result.zone (.player payer .permanent)).contains enemy &&
    (result.zone (.player opponent .hand)).contains ineligible &&
    (result.zone (.player opponent .graveyard)).any (fun id => (result.cardDefOf? id).any (·.id == lightning.id)) ==
      discard

private def splatterScenario : Option Bool := do
  let (s, _) ← placeInHand board opponent lightning
  let first := (intimidateHandFront s payer opponent).1
  let (s, _) ← placeInHand first opponent aura
  let second := (intimidateHandFront s payer opponent).1
  let [hiddenLightning, hiddenAura] := second.delayedTriggers.map (·.source) | none
  let (s, other) ← placeInHand second opponent aura
  let (s, unrelated, _) ← banishOne s other true
  let (s, attack) ← placeInHand s payer splatter
  let starting ← runActions s (act (.playCard attack) :: passBoth ++ passBoth)
  let blocked ← runActions starting (defend .defendDone :: passBoth ++ passBoth)
  let choosing ← resolveSingleTrigger blocked
  let .chooseShuffleCards _ 1 choices [] _ (some search) :: _ := choosing.pending | none
  let settled ← runActions choosing [act (.pickShuffleCard (some hiddenLightning)), act (.pickShuffleCard none)]
  let graveyard := settled.zone (.player opponent .graveyard)
  let banished := settled.zone (.player opponent .banished)
  return choices == [hiddenLightning, hiddenAura] && search.viewedCards == some [] &&
    (runActions choosing [act (.pickShuffleCard (some unrelated))]).isNone &&
    (runActions choosing [act (.pickShuffleCard none)]).isNone &&
    graveyard.any (fun id => (settled.obj? id).any (!·.faceDown) &&
      (settled.cardDefOf? id).any (·.id == lightning.id)) &&
    banished.contains hiddenAura && banished.contains unrelated && !banished.contains hiddenLightning

#guard flash.wfBool
#guard splatter.wfBool
#guard flashScenario true == some true
#guard flashScenario false == some true
#guard splatterScenario == some true

end FabTest.RosettaChoiceCards
