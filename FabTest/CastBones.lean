module

import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.CastBones

open Fab FabCards FabTest.CruSimulationFixtures

private def castBones := HVY.HVY_014_R
private def kayo := HVY.HVY_001
private def might := TCC.TCC_105
private def agility := HVY.HVY_240

private def strike : CardDef := {
  id := ⟨"Cast Bones attack fixture"⟩
  front := { name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 5 } }

private def missed : CardDef := {
  id := ⟨"Cast Bones nonmatching fixture"⟩
  front := { name := "Fixture Other", types := [.instant] } }

private def board : Option GameState := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[castBones, kayo, might, agility, strike, missed]⟩, active := some payer
    turn := 4, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, _) ← placeCard s payer .hero kayo
  return s

private def playCast (s : GameState) : Option (GameState × List Event) := do
  let (s, spell) ← placeInHand s payer castBones
  let prepared ← runActions s [⟨.player payer, .playCard spell⟩, ⟨.player payer, .pass⟩]
  (step 64 prepared ⟨.player opponent, .pass⟩).toOption

private def shufflePrefix : Option Bool := do
  let s ← board
  let list := [missed, strike, strike, strike, strike, missed, strike, strike]
  let start ← list.reverse.foldlM (fun s card => (placeCard s payer .deck card).map Prod.fst) s
  let start := createTokens start payer might.id 2
  let deck := Zone.player payer .deck
  let ids := start.zone deck
  let (waiting, events) ← playCast start
  let firstCards := ids.take 6
  let suffix := ids.drop 6
  let revealed := events.filterMap fun
    | .revealed player id _ => if player == payer then some id else none
    | _ => none
  let answer := ⟨.chance, .shuffleOrder firstCards.reverse⟩
  let resolved ← runActions waiting [answer]
  return castBones.wfBool && revealed == firstCards && waiting.pending.head? == some (.chanceShufflePrefix deck 6) &&
    !(decide (Legal waiting ⟨.chance, .shuffleOrder ids.reverse⟩)) &&
    waiting.zone deck == ids && resolved.zone deck == firstCards.reverse ++ suffix &&
    controlledPermanentCount resolved payer might.id == 6 &&
    controlledPermanentCount resolved payer agility.id == 1

private def empty : Option Bool := do
  let s ← board
  let (resolved, events) ← playCast (createTokens s payer might.id 6)
  return !events.any (fun | .revealed .. => true | _ => false) &&
    controlledPermanentCount resolved payer might.id == 6 &&
    controlledPermanentCount resolved payer agility.id == 1

#guard shufflePrefix == some true
#guard empty == some true

end FabTest.CastBones
