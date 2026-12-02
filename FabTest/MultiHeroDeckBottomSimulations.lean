module

import FabCards.OMN
import FabCards.ROS
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabCards.ROS
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.MultiHeroDeckBottomSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.ROS FabCards.OMN

private def earth : CardDef :=
  { id := ⟨"Earth fixture"⟩
    front := { name := "Earth fixture", supertypes := [.talent .earth], types := [.action] } }

private def filler : CardDef :=
  { id := ⟨"Deck bottom fixture"⟩, front := { name := "Deck bottom fixture", types := [.action] } }

private def aura (cost : Nat) : CardDef :=
  let name := "Earth test aura " ++ toString cost
  { id := ⟨name⟩
    front :=
      { name, supertypes := [.talent .earth], types := [.action], subtypes := [.aura],
        cost := some { actionPoints := 1, resources := cost } } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [earth, filler]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 12 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def choose (player : PlayerId) (id : Option ObjId) : Action :=
  ⟨.player player, .pickShuffleCard id⟩

private def confirm (s : GameState) (player : PlayerId) (id : ObjId) : Option GameState :=
  runActions s [choose player (some id), choose player none]

private def addMaterials (s : GameState) : Option (GameState × List ObjId) :=
  (List.range 3).foldlM (fun (state, ids) _ => do
    let (next, id) ← placeCard state payer .graveyard earth
    return (next, id :: ids)) (s, [])

private def decompose (s : GameState) (ids : List ObjId) : Option GameState :=
  runActions s (ids.map (choose payer ∘ some) ++ [choose payer none])

private def staged (s : GameState) (fromArsenal : Bool) (theirCard : Bool) :
    Option (GameState × ObjId × Option ObjId × ObjId × ObjId) := do
  let zone := if fromArsenal then ZoneKind.arsenal else .hand
  let (s, ours) ← placeCard s payer zone filler
  let (s, theirId) ← if theirCard then (placeCard s opponent zone filler).map (fun (s, id) => (s, some id))
    else some (s, none)
  let (s, ourTop) ← placeCard s payer .deck earth
  let (s, theirTop) ← placeCard s opponent .deck earth
  let prepared := if fromArsenal then
    (ours :: theirId.toList).foldl (fun state id => updateSingleObject state id fun obj =>
      { obj with faceDown := true }) s
    else s
  return (prepared, ours, theirId, ourTop, theirTop)

private def selectedInDeck (s : GameState) (player : PlayerId) (first : ObjId) (count : Nat) : Bool :=
  let cards := s.zone (.player player .deck)
  cards.head? == some first && cards.length == count &&
    (count == 1 || (cards.getLast?.bind s.cardDefOf?).any (·.id == filler.id))

private def earthAttack (source : CardDef) (fromArsenal : Bool) : Option Bool := do
  let (s, cast) ← placeInHand (board [source]) payer source
  let (s, ours, theirs, ourTop, theirTop) ← staged s fromArsenal true
  let target ← theirs
  let (s, material) ← addMaterials s
  let (s, publicEarth) ← placeCard s payer .banished earth
  let (s, faceDownEarth) ← placeCard s payer .banished earth
  let initial := updateSingleObject s faceDownEarth fun obj => { obj with faceDown := true }
  let attacked ← runActions initial (play cast :: passBoth)
  let enrolled ← resolveSingleTrigger attacked
  let paying ← decompose enrolled material
  let firstPick ← confirm paying payer ours
  let settled ← confirm firstPick opponent target
  let link ← settled.combat.bind CombatChain.activeLink?
  let (removed, _) ← moveObj settled publicEarth (.player payer .graveyard)
  let printed := (source.front.power.getD 0).toNat
  return (legalActions paying).contains (choose payer (some ours)) &&
    !(legalActions paying).contains (choose payer none) &&
    !(legalActions paying).contains (choose payer (some target)) &&
    (legalActions firstPick).contains (choose opponent (some target)) &&
    firstPick.locate ours == paying.locate ours && firstPick.locate target == paying.locate target &&
    selectedInDeck settled payer ourTop 2 && selectedInDeck settled opponent theirTop 2 &&
    linkAttackPower settled link == printed + 4 && linkAttackPower removed link == printed

#guard earthAttack ROS_031_R false == some true
#guard earthAttack ROS_032_Y true == some true

private def conscience (source : CardDef) (theirCard : Bool) : Option Bool := do
  let ponder := FabCards.DYN.DYN_244
  let (s, attack) ← placeInHand (board [source, ponder]) payer source
  let (s, ours, theirs, ourTop, theirTop) ← staged s false theirCard
  let guarding ← runActions s (play attack :: passBoth ++ passBoth)
  let hit ← runActions guarding (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let choosing ← resolveSingleTrigger hit
  let firstChoice ← confirm choosing payer ours
  let settled ← match theirs with
    | some id => confirm firstChoice opponent id
    | none => some firstChoice
  return controlledPermanentCount settled payer ponder.id == 1 &&
    controlledPermanentCount settled opponent ponder.id == 1 &&
    selectedInDeck settled payer ourTop 2 &&
    selectedInDeck settled opponent theirTop (if theirCard then 2 else 1)

#guard [OMN_041_R, OMN_042_Y, OMN_043_B].all fun card =>
  [false, true].all fun theirCard => conscience card theirCard == some true

private def sowing (previousLife : Nat) (acceptSearch : Bool) : Option Bool := do
  let spell := FabCards.PEN.PEN_214_R
  let (s, cast) ← placeInHand (board [spell, aura 0, aura 1, aura 2]) payer spell
  let (s, zero) ← placeCard s payer .deck (aura 0)
  let (s, one) ← placeCard s payer .deck (aura 1)
  let (s, two) ← placeCard s payer .deck (aura 2)
  let (s, material) ← addMaterials s
  let ready := { s with lifeGainsThisTurn := [(payer, previousLife)] }
  let paid ← runActions ready (play cast :: passBoth)
  let searching ← decompose paid material
  let result ← runActions searching [⟨.player payer, .pickMay acceptSearch⟩]
  if !acceptSearch then return result.lifeOf payer == 31 && (result.zone (.player payer .deck)).head? == some two
  let available := legalActions result
  let chosen := if previousLife == 0 then zero else one
  let awaitingShuffle ← confirm result payer chosen
  let settled ← runActions awaitingShuffle [⟨.chance, .shuffleOrder (awaitingShuffle.zone (.player payer .deck))⟩]
  return available.contains (choose payer (some zero)) &&
    available.contains (choose payer (some one)) == (previousLife > 0) &&
    !(available.contains (choose payer (some two))) &&
    (settled.zone (.player payer .deck)).head? == some chosen &&
    settled.lifeOf payer == 31

#guard [0, 1].all fun earlier =>
  [false, true].all fun chooseSearch => sowing earlier chooseSearch == some true

end FabTest.MultiHeroDeckBottomSimulations
