module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.HyperScrapper

open Fab FabCards FabTest.CruSimulationFixtures

private def scrapper := EVO.EVO_100_B
private def driver := DYN.Meta.DYN_111_Y_meta

private def item : CardDef := {
  id := ⟨"Hyper Scrapper Item fixture"⟩
  front := { name := "Fixture Item", types := [.action], subtypes := [.item] } }

private def other : CardDef := {
  id := ⟨"Hyper Scrapper other card fixture"⟩
  front := { name := "Fixture Other", types := [.action] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def x (count : Nat) : Action := act (.pickVariableResources (some count))
private def pick (card : ObjId) : Action := act (.pickShuffleCard (some card))
private def confirm : Action := act (.pickShuffleCard none)

private def scenario (count : Nat) (selectOtherItem : Bool) : Option Bool := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[scrapper, driver, item, other]⟩, active := some payer
    turn := 4, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 6, actionPoints := 1 }
  let (s, first) ← placeCard s payer .graveyard driver
  let (s, second) ← placeCard s payer .graveyard driver
  let (s, third) ← placeCard s payer .graveyard driver
  let (s, spare) ← placeCard s payer .graveyard item
  let (s, excluded) ← placeCard s payer .graveyard other
  let (s, held) ← placeInHand s payer scrapper
  let announcing ← runActions s [act (.playCard held)]
  let choices ← runActions announcing [x count]
  let material := if selectOtherItem then spare else third
  let selection := ([first, second, material, spare].take count).map pick
  let paid ← if count == 0 then some choices else runActions choices (selection ++ [confirm])
  let triggered ← runActions paid passBoth
  let settled ← resolveSingleTrigger triggered
  let link ← settled.combat.bind CombatChain.activeLink?
  let reward := count ≥ 3 && !selectOtherItem
  return scrapper.wfBool && !(legalActions announcing).contains (x 5) &&
    !(legalActions choices).contains (pick excluded) && link.declaredX == count &&
    (settled.zone (.player payer .banished)).length == count &&
    linkAttackPower settled link == 2 + count &&
    linkHasKeyword settled link .goAgain == reward &&
    (settled.poolOf payer).resources == 6 - count + (if reward then 6 else 0)

#guard scenario 0 false == some true
#guard scenario 2 false == some true
#guard scenario 3 true == some true
#guard scenario 3 false == some true
#guard scenario 4 false == some true

end FabTest.HyperScrapper
