module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.KnickKnack

open Fab FabCards FabTest.CruSimulationFixtures

private def knick := EVR.EVR_159_R
private def item (name : String) (gold : Bool := false) : CardDef := {
  id := ⟨name⟩, front := {
    name, types := [.action], subtypes := [.item],
    abilities := if gold then [.static_ none .self_ .countsAsGold] else [] } }
private def copper := item "Copper"
private def silver := item "Silver"
private def aegis := item "Fixture Aegis" true
private def amulet := item "Amulet of Testing"
private def potion := item "Testing Potion"
private def talisman := item "Talisman of Testing"
private def filler := item "NotAPotion"

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[knick, copper, silver, aegis, amulet, potion, talisman, filler]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 3 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def pick (id : Option ObjId) : Action := act (.pickShuffleCard id)

private def search (s : GameState) (target rejected : ObjId) : Option GameState := do
  let .chooseShuffleCards _ 1 candidates [] _ _ :: _ := s.pending | none
  if !candidates.contains target || candidates.contains rejected then none else
  let chosen ← runActions s [pick (some target), pick none]
  let .chanceShuffle (.player who .deck) :: _ := chosen.pending | none
  if who != payer then none else
  runActions chosen [⟨.chance, .shuffleOrder (chosen.zone (.player payer .deck))⟩]

private def repeatedSearches : Option Bool := do
  let (s, card) ← placeInHand board payer knick
  let (s, a) ← placeCard s payer .permanent copper
  let (s, b) ← placeCard s payer .permanent copper
  let (s, c) ← placeCard s payer .permanent copper
  let (s, d) ← placeCard s payer .permanent silver
  let (s, e) ← placeCard s payer .permanent silver
  let (s, f) ← placeCard s payer .permanent aegis
  let (s, first) ← placeCard s payer .deck amulet
  let (s, second) ← placeCard s payer .deck potion
  let (s, third) ← placeCard s payer .deck talisman
  let (s, other) ← placeCard s payer .deck filler
  let started ← runActions s [act (.playCard card)]
  let spend := [a, b, c, d, e, f].map (pick ∘ some)
  let resolving ← runActions started (spend ++ [pick none] ++ passBoth)
  let search1 ← search resolving first other
  let search2 ← search search1 second other
  let search3 ← search search2 third other
  return knick.wfBool && (search3.zone (.player payer .permanent)).length == 3 &&
    (search3.zone (.player payer .deck)) == [other] &&
    (search3.poolOf payer).resources == 0 &&
    !search3.pending.any (fun | .chooseShuffleCards .. => true | _ => false)

private def noTreasure : Option Bool := do
  let (s, card) ← placeInHand board payer knick
  let (s, available) ← placeCard s payer .permanent aegis
  let (s, first) ← placeCard s payer .deck amulet
  let (s, other) ← placeCard s payer .deck filler
  let resolving ← runActions s ([act (.playCard card), pick none] ++ passBoth)
  let ended ← search resolving first other
  return (ended.zone (.player payer .permanent)).length == 2 &&
    (ended.zone (.player payer .permanent)).contains available &&
    !ended.pending.any (fun | .chooseShuffleCards .. => true | _ => false)

#guard repeatedSearches == some true
#guard noTreasure == some true

end FabTest.KnickKnack
