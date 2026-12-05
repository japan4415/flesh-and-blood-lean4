module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.RosettaEarthAndThoughtSimulations

open Fab FabCards FabCards.ROS FabTest.CruSimulationFixtures

private def plain : CardDef :=
  { id := ⟨"fixture-earth-plain"⟩, front := { name := "Fixture plain", types := [.action] } }

private def earth : CardDef :=
  { id := ⟨"fixture-earth-card"⟩
    front := { name := "Fixture Earth card", types := [.action], supertypes := [.talent .earth] } }

private def attack : CardDef :=
  { id := ⟨"fixture-earth-strike"⟩
    front := {
      name := "Fixture strike", types := [.action], subtypes := [.attack]
      power := some 6, cost := some { actionPoints := 1 } } }

private def selfDamage (name : String) (amount : Nat) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.instant], playEffect := some {
      body := .prim (.dealDamage .generic .controller (.const (Int.ofNat amount))) } } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨earth :: plain :: attack :: cards⟩, active := some payer
    turn := 5, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 8 }

private def banishedEarth (s : GameState) (player : PlayerId) (count : Nat) : Option GameState :=
  (List.replicate count earth).foldlM (fun state card => (placeCard state player .banished card).map Prod.fst) s

private def faceUp (s : GameState) (id : ObjId) (up : Bool) : GameState :=
  updateSingleObject s id fun object => { object with faceDown := !up }

private def play (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (⟨.player payer, .playCard id⟩ :: passBoth)

private def barkskin (beforeResolution afterResolution : Bool) : Option Bool := do
  let token := ELE.ELE_109
  let (s, armor) ← placeCard (board [ROS_028, token]) opponent .chest ROS_028
  let s ← banishedEarth s opponent 3
  let (s, fourth) ← placeCard s opponent .banished earth
  let (s, strike) ← placeInHand (faceUp s fourth beforeResolution) payer attack
  let defending ← runActions s (⟨.player payer, .playCard strike⟩ :: (passBoth ++ passBoth))
  let assigned ← runActions defending [⟨.player opponent, .defendCard armor⟩, ⟨.player opponent, .defendDone⟩]
  let prepared := faceUp assigned fourth afterResolution
  let rewarded ← resolveSingleTrigger prepared
  return assigned.pendingTriggers.length == 1 &&
    controlledPermanentCount rewarded opponent token.id == (if afterResolution then 1 else 0)

#guard barkskin false true == some true
#guard barkskin true false == some true

private def helm : Option Bool := do
  let (s, armor) ← placeCard (board [ROS_029]) opponent .head ROS_029
  let s ← banishedEarth s opponent 3
  let (s, fourth) ← placeCard s opponent .banished earth
  let hidden := faceUp s fourth false
  let (s, strike) ← placeInHand hidden payer attack
  let defending ← runActions s (⟨.player payer, .playCard strike⟩ :: (passBoth ++ passBoth))
  let assigned ← runActions defending [⟨.player opponent, .defendCard armor⟩, ⟨.player opponent, .defendDone⟩]
  let link ← assigned.combat.bind CombatChain.activeLink?
  let nowFour := faceUp assigned fourth true
  return objEffectiveDefense hidden armor == some 1 && objEffectiveDefense (faceUp hidden fourth true) armor == some 2 &&
    linkTotalDefense assigned link == 1 && linkTotalDefense nowFour link == 2 &&
    linkTotalDefense (faceUp nowFour fourth false) link == 1

#guard helm == some true

private def grounded : Option Bool := do
  let ping := selfDamage "Fixture one damage" 1
  let blow := selfDamage "Fixture two damage" 2
  let (s, armor) ← placeCard (board [ROS_030, ping, blow]) payer .legs ROS_030
  let s ← banishedEarth s payer 3
  let (s, _) ← placeCard s opponent .banished earth
  let (s, _) ← placeCard s payer .banished plain
  let (s, fourth) ← placeCard s payer .banished earth
  let (s, first) ← placeInHand s payer ping
  let (s, second) ← placeInHand s payer blow
  let activation : Action := ⟨.player payer, .activateAbility armor 0⟩
  let paid ← runActions s [activation]
  let below := faceUp paid fourth false
  let ready ← runActions below passBoth
  let shielded ← play ready first
  let struck ← play shielded second
  return !(legalActions (faceUp s fourth false)).contains activation &&
    (legalActions s).contains activation && (paid.locate armor).isNone &&
    shielded.lifeOf payer == 30 && struck.lifeOf payer == 29

#guard grounded == some true

private def seasons (card : CardDef) (power : Nat) : Option Bool := do
  let s ← banishedEarth (board [card]) payer 3
  let (s, fourth) ← placeCard s payer .banished earth
  let (s, strike) ← placeInHand (faceUp s fourth false) payer card
  let attacking ← play s strike
  let link ← attacking.combat.bind CombatChain.activeLink?
  let ready := faceUp attacking fourth true
  let (lost, _) ← moveObj ready fourth (.player payer .graveyard)
  return linkAttackPower attacking link == power && linkAttackPower ready link == power + 4 &&
    linkAttackPower lost link == power

#guard [(ROS_058_R, 4), (ROS_059_Y, 3), (ROS_060_B, 2)].all fun (card, power) =>
  seasons card power == some true

private def save (card : CardDef) (limit : Nat) (takeCards : Bool) : Option Bool := do
  let token := DYN.DYN_244
  let s := board [card, token]
  let (s, rival) ← placeCard s opponent .graveyard plain
  let (s, forbidden) ← placeCard s payer .graveyard attack
  let (s, choices) ← (List.replicate 4 plain).foldlM
    (fun (s, ids) card => do
      let (placed, id) ← placeCard s payer .graveyard card
      return (placed, id :: ids)) (s, [])
  let (s, casting) ← placeInHand s payer card
  let searching ← play s casting
  let pick (id : ObjId) : Action := ⟨.player payer, .pickShuffleCard (some id)⟩
  let confirm : Action := ⟨.player payer, .pickShuffleCard none⟩
  let selected := if takeCards then choices.take limit else []
  let chosen ← runActions searching (selected.map pick)
  let shuffling ← runActions chosen [confirm]
  let deck := Zone.player payer .deck
  let done ← runActions shuffling [⟨.chance, .shuffleOrder (shuffling.zone deck).reverse⟩]
  return !(legalActions searching).contains (pick forbidden) && !(legalActions searching).contains (pick rival) &&
    (!takeCards || !(choices.drop limit).any (fun id => (legalActions chosen).contains (pick id))) &&
    shuffling.pending.head? == some (.chanceShuffle deck) &&
    (done.zone deck).length == selected.length && (done.zone (.player payer .graveyard)).contains forbidden &&
    controlledPermanentCount shuffling payer token.id == 0 &&
    controlledPermanentCount done payer token.id == 1 && (done.poolOf payer).resources == 6

#guard [(ROS_179_R, 3), (ROS_180_Y, 2), (ROS_181_B, 1)].all fun (card, limit) =>
  save card limit true == some true && save card limit false == some true

end FabTest.RosettaEarthAndThoughtSimulations
