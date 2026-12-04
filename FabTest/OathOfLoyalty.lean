module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.OathOfLoyalty

open Fab FabCards FabTest.CruSimulationFixtures

private def oath := HNT.HNT_149_R

private def instant (draconic : Bool) : CardDef := {
  id := ⟨if draconic then "Oath Draconic Fixture" else "Oath Generic Fixture"⟩
  front := {
    name := "Fixture Instant", types := [.instant], cost := some {},
    supertypes := if draconic then [.talent .draconic] else [] } }

private def actionCard : CardDef := {
  id := ⟨"Oath Action Fixture"⟩
  front := { name := "Fixture Action", types := [.action], cost := some {}, keywords := [.goAgain] } }

private def amulet : CardDef := {
  id := ⟨"Oath Ability Fixture"⟩
  front := {
    name := "Fixture Amulet", types := [.action], subtypes := [.item],
    abilities := [
      .activated .action false { actionPoints := 1 } [] none true { body := .nop },
      .activated .instant false {} [] none false { body := .nop } ] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[oath, instant false, instant true, actionCard, amulet]⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def firstAction (activate : Bool) : Option Bool := do
  let (s, pledge) ← placeInHand board payer oath
  let (s, card) ← placeInHand s payer actionCard
  let (s, source) ← placeCard s payer .permanent amulet
  let first := if activate then act (.activateAbility source 0) else act (.playCard card)
  let resolved ← runActions s (first :: passBoth)
  return canPlayCard s payer pledge && !canPlayCard resolved payer pledge && resolved.tookActionThisTurn.contains payer

private def restriction : Option Bool := do
  let (s, prior) ← placeInHand board payer (instant false)
  let (s, generic) ← placeInHand s payer (instant false)
  let (s, draconic) ← placeInHand s payer (instant true)
  let (s, pledge) ← placeInHand s payer oath
  let (s, another) ← placeInHand s payer oath
  let (s, source) ← placeCard s payer .permanent amulet
  let early ← runActions s (act (.playCard prior) :: passBoth)
  let paid ← runActions early [act (.playCard pledge)]
  let [trig] := paid.pendingTriggers | none
  let stacked ← runActions paid [act (.pickTriggerStart payer), act (.pickTrigger trig.id)]
  let restricted ← runActions stacked passBoth
  return oath.wfBool && canPlayCard early payer pledge && !canPlayCard restricted payer another &&
    canPlayCard stacked payer generic && !canPlayCard restricted payer generic &&
    canPlayCard restricted payer draconic &&
    (legalActions restricted).contains (act (.activateAbility source 1))

#guard firstAction false == some true
#guard firstAction true == some true
#guard restriction == some true

end FabTest.OathOfLoyalty
