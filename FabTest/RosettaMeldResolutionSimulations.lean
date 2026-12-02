module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.RosettaMeldResolutionSimulations

open Fab FabCards.ROS FabTest.CruSimulationFixtures

private def hero : CardDef :=
  { id := ⟨"fixture-meld-hero"⟩, front := { name := "Fixture hero", types := [.hero], life := some 30 } }

private def ally : CardDef :=
  { id := ⟨"fixture-meld-ally"⟩
    front := { name := "Fixture ally", types := [.action], subtypes := [.ally], life := some 10 } }

private def instant (name : String) (body : Effect) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.instant], playEffect := some { body } } }

private def life := instant "Fixture gain life" (.prim (.gainLife .controller (.const 2)))
private def damage := instant "Fixture arcane damage" (.prim (.dealDamage .arcane .opposingHero (.const 1)))

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨hero :: ally :: life :: damage :: cards⟩, active := some payer
    turn := 5, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 10 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def play (s : GameState) (id : ObjId) (mode : MeldMode := .left) : Option GameState :=
  runActions s (act (.playCard id false mode) :: passBoth)

private def growth (mode : MeldMode) : Option Bool := do
  let card := ROS_017_Y
  let (s, casting) ← placeInHand (board [card]) payer card
  let (s, response) ← placeInHand s payer life
  let (s, bolt) ← placeInHand s payer damage
  let first ← play s casting mode
  let between ← if mode == .both then play first response else some first
  let finished ← if mode == .both then runActions between passBoth else some between
  let ping ← play finished bolt
  let expected := if mode == .both then 3 else 0
  return (ampReplacements first payer).isEmpty && (first.zone .stack).length == (if mode == .both then 1 else 0) &&
    first.lifeOf payer == (if mode == .left then 30 else 31) &&
    finished.lifeOf payer == (if mode == .both then 33 else if mode == .left then 30 else 31) &&
    (ampReplacements finished payer).length == (if expected == 0 then 0 else 1) &&
    ping.lifeOf opponent == 29 - (Int.ofNat expected) &&
    (ping.poolOf payer).actionPoints == 3 && (ampReplacements ping payer).isEmpty

#guard [MeldMode.left, .right, .both].all fun mode => growth mode == some true

private def pulsing (mode : MeldMode) (targetHero depart : Bool) : Option Bool := do
  let card := ROS_018_R
  let (s, _) ← placeCard (board [card]) payer .hero hero
  let (s, rival) ← placeCard s opponent .hero hero
  let (s, friend) ← placeCard s opponent .permanent ally
  let (s, casting) ← placeInHand s payer card
  let beginning ← runActions s [act (.playCard casting false mode)]
  let aimed ← if mode == .right then some beginning else
    runActions beginning [act (.pickObjectTarget (if targetHero then rival else friend))]
  let first ← runActions aimed passBoth
  let between := if depart then (destroyObject first friend).1 else first
  let finished ← if mode == .both then runActions between passBoth else some between
  let hits := mode != .right && !depart
  let expectedDamage := if hits then 4 else 0
  return first.lifeOf payer == (if mode == .left then 30 else 31) &&
    finished.lifeOf opponent == 30 - (if targetHero then expectedDamage else 0) &&
    (depart || (livingPermanent? finished friend).any
      (fun (_, hp) => hp == 10 - (if targetHero then 0 else expectedDamage))) &&
    (first.zone .stack).length == (if mode == .both then 1 else 0) &&
    (finished.zone .stack).isEmpty &&
    (finished.poolOf payer).actionPoints == (if mode == .right then 3 else 2) &&
    (finished.poolOf payer).resources == (if mode == .both then 8 else 9)

#guard [MeldMode.left, .right, .both].all fun mode =>
  [false, true].all fun targetHero => pulsing mode targetHero false == some true
#guard pulsing .both false true == some true

end FabTest.RosettaMeldResolutionSimulations
