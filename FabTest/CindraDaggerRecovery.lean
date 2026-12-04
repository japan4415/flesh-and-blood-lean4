module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.CindraDaggerRecovery

open Fab FabCards FabTest.CruSimulationFixtures

private def dagger (name : String) (handedness : Subtype) (draconic : Bool := true) : CardDef := {
  id := ⟨name⟩
  front := {
    name, types := [.weapon], subtypes := [.dagger, handedness]
    supertypes := if draconic then [.talent .draconic] else []
    power := some 1, abilities := [WTR.weaponAttackAbility 1] } }

private def light := dagger "Fixture Draconic Dagger" .oneHanded
private def heavy := dagger "Fixture Two-Handed Draconic Dagger" .twoHanded
private def foreign := dagger "Fixture Generic Dagger" .oneHanded false

private def strike : CardDef := {
  id := ⟨"Cindra hit fixture"⟩
  front := {
    name := "Fixture Strike", types := [.action], subtypes := [.attack], power := some 2,
    cost := some { actionPoints := 1 } } }

private def board (hero : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[hero, HNT.HNT_167, light, heavy, foreign, strike]⟩, active := some payer
    turn := 3, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 3 }

private def choose (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩

private def recover (hero : CardDef) (takeHeavy : Bool) : Option Bool := do
  let (s, source) ← placeCard (board hero) payer .hero hero
  let (s, first) ← placeCard s payer .graveyard light
  let (s, second) ← placeCard s payer .graveyard light
  let (s, bulky) ← placeCard s payer .graveyard heavy
  let (s, decoy) ← placeCard s payer .graveyard foreign
  let activation : Action := ⟨.player payer, .activateAbility source 1⟩
  let choosing ← runActions s (activation :: passBoth)
  let chosen ← runActions choosing [choose (some (if takeHeavy then bulky else first))]
  let completed ← runActions chosen
    ((if takeHeavy then [] else [choose (some second)]) ++ [choose none])
  let weapons := completed.zone (.player payer .weapon)
  let card := if takeHeavy then heavy else light
  return hero.wfBool && !(legalActions choosing).contains (choose (some decoy)) &&
    !(legalActions chosen).contains (choose (some (if takeHeavy then second else bulky))) &&
    weapons.length == (if takeHeavy then 1 else 2) &&
    weapons.all (fun id => (completed.cardDefOf? id).any (·.id == card.id)) &&
    completed.locate decoy == some (.player payer .graveyard) &&
    (completed.poolOf payer).resources == 0 && !(legalActions completed).contains activation

private def hit (hero : CardDef) (marked : Bool) : Option Bool := do
  let (s, _) ← placeCard (board hero) payer .hero hero
  let (s, card) ← placeInHand s payer strike
  let s := if marked then markPlayer s opponent else s
  let defending ← runActions s (⟨.player payer, .playCard card⟩ :: passBoth ++ passBoth)
  let struck ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let completed ← if marked then resolveSingleTrigger struck else some struck
  let fealty := (completed.zone (.player payer .permanent)).filter fun id =>
    (completed.cardDefOf? id).any (·.id == HNT.HNT_167.id)
  return fealty.length == (if marked then 1 else 0)

#guard [HNT.HNT_054, HNT.HNT_055].all fun hero =>
  recover hero false == some true && recover hero true == some true &&
  hit hero false == some true && hit hero true == some true

end FabTest.CindraDaggerRecovery
