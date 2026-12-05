module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.RosettaPaidCardHistory

open Fab FabCards FabTest.CruSimulationFixtures

private def flash : CardDef :=
  { id := ⟨"Fixture instant"⟩
    front := { name := "Fixture instant", types := [.instant], cost := some {} } }

private def advanceCard (lightning : Bool) : CardDef :=
  { id := ⟨if lightning then "Fixture Lightning action" else "Fixture other action"⟩
    front := {
      name := "Fixture action", types := [.action], keywords := [.goAgain],
      supertypes := if lightning then [.talent .lightning] else [],
      cost := some { actionPoints := 1 } } }

private def plain : CardDef :=
  { id := ⟨"Fixture plain action"⟩
    front := { name := "Fixture plain action", types := [.action], cost := some { actionPoints := 1 } } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, flash, advanceCard true, advanceCard false, plain]⟩,
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 40).setPool payer { resources := 8, actionPoints := 4 }

private def play (s : GameState) (card : CardDef) (asInstant : Bool := false) : Option GameState := do
  let (s, held) ← placeInHand s payer card
  runActions s (act (.playCard held asInstant) :: passBoth)

private def twinkle : Option Bool := do
  let card := ROS.ROS_073
  let (s, gear) ← placeCard (board card) payer .legs card
  let useGear := act (.activateAbility gear 0)
  let permission : ContinuousEffect := {
    id := s.nextTimestamp, source := gear, controller := payer, target := .player payer,
    op := .nextCardAsInstant { types := [.action] } 0, duration := .thisTurn, timestamp := ⟨s.nextTimestamp⟩ }
  let fast ← play { s with activeEffects := [permission] } (advanceCard true) true
  let instant ← play fast flash
  let shield ← runActions instant (useGear :: passBoth)
  let damaged := (applyDamageWithPrevention shield payer .arcane 3).1
  return card.front.wfBool && !(legalActions s).contains useGear &&
    !(legalActions fast).contains useGear && (legalActions instant).contains useGear &&
    (shield.locate gear).isNone && damaged.lifeOf payer == 19

#guard twinkle == some true

private def greaves : Option Bool := do
  let card := ROS.ROS_071
  let (s, gear) ← placeCard (board card) payer .legs card
  let (s, earlier) ← placeInHand s payer flash
  let later ← runActions s ([act (.playCard earlier), act (.activateAbility gear 0)] ++ passBoth ++ passBoth)
  let first ← play later flash
  let second ← play first flash
  return card.front.wfBool && (later.locate gear).isNone &&
    (later.poolOf payer).actionPoints == (s.poolOf payer).actionPoints &&
    (first.poolOf payer).actionPoints == (s.poolOf payer).actionPoints + 1 &&
    (second.poolOf payer).actionPoints == (s.poolOf payer).actionPoints + 2

#guard greaves == some true

private def funnel (latest : Option Bool) : Option Bool := do
  let card := ROS.ROS_074_B
  let s := board card
  let prepared ← match latest with
    | none => some s
    | some lightning => do
      let earlier ← play s (advanceCard true)
      play earlier (advanceCard lightning)
  let withInstant ← play prepared flash
  let attacking ← play withInstant card
  let rewarded ← resolveSingleTrigger attacking
  let link ← rewarded.combat.bind CombatChain.activeLink?
  let finished ← runActions rewarded (passBoth ++ [other .defendDone] ++ passBoth ++ passBoth ++ passBoth ++ passBoth)
  let instant ← play finished flash
  let done ← play instant plain
  let expected := if latest == some true then (instant.poolOf payer).actionPoints
    else (instant.poolOf payer).actionPoints - 1
  return card.front.wfBool && linkHasKeyword rewarded link .goAgain == (latest == some true) &&
    (done.poolOf payer).actionPoints == expected

#guard [none, some false, some true].all fun latest => funnel latest == some true

end FabTest.RosettaPaidCardHistory
