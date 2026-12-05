module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.PoundOfFlesh

open Fab FabCards FabTest.CruSimulationFixtures

private def pound := PEN.PEN_189_B
private def third : PlayerId := ⟨2⟩
private def fourth : PlayerId := ⟨3⟩

private def attack (label : String) (power : Nat) : CardDef :=
  { id := ⟨label⟩
    front := { name := label, types := [.action], subtypes := [.attack], power := some power } }

private def select (s : GameState) (chooser : PlayerId) (card : ObjId) :
    Option (GameState × List Event) := do
  let .chooseModal _ _ _ _ choices (some player) :: _ := s.pending | none
  if player != chooser then none else
  let choice ← choices.findIdx? fun
    | .prim (.heroGroup (.banishHandForPower _ _ _ selected)) => selected == some card
    | _ => false
  (step 64 s ⟨.player chooser, .pickMode choice⟩).toOption

private def banishedId (player : PlayerId) (original : ObjId) (events : List Event) : Option ObjId :=
  events.findSome? fun
    | .moved old current (.player formerOwner .hand) (.player destination .banished) =>
      if old == original && formerOwner == player && destination == player then some current else none
    | _ => none

private def clockwise : Option Bool := do
  let low := attack "Pound test low power" 5
  let high := attack "Pound test high power" 6
  let initial : GameState := {
    config := { format := .upf, mode := .upf 4 }, cards := ⟨[pound, low, high]⟩,
    active := some third, turn := 4, phase := .actionPhase,
    turnOrder := [third, fourth, payer, opponent], pending := [.priority third 0] }
  let s := (((initial.setLife payer 20).setLife opponent 20).setLife third 20).setLife fourth 20
  let (s, source) ← placeCard s payer .graveyard pound
  let (s, strong) ← placeInHand s payer high
  let (s, _) ← placeInHand s payer low
  let (s, weak) ← placeInHand s opponent low
  let (s, missed) ← placeInHand s opponent high
  let (s, single) ← placeInHand s fourth high
  let body := pound.front.playEffect.map EffectDef.body |>.getD .nop
  let (first, _) ← (advance 64 { s with pending := .run payer source false [] [body] :: s.pending } []).toOption
  let (second, firstEvents) ← select first payer strong
  let (done, lastEvents) ← select second opponent weak
  let banishedStrong ← banishedId payer strong firstEvents
  let banishedWeak ← banishedId opponent weak lastEvents
  let banishedSingle ← banishedId fourth single lastEvents
  return pound.wfBool && pound.front.keywords.contains .goAgain &&
    firstEvents.contains (.banished payer banishedStrong false (some payer)) &&
    (second.zone (.player payer .banished)).contains banishedStrong && second.lifeOf opponent == 20 &&
    (done.zone (.player opponent .banished)).contains banishedWeak &&
    (done.zone (.player opponent .hand)).contains missed &&
    (done.zone (.player fourth .banished)).contains banishedSingle &&
    lastEvents.contains (.lifeLost opponent 1) && lastEvents.contains (.lifeLost third 1) &&
    done.lifeOf payer == 20 && done.lifeOf opponent == 19 && done.lifeOf third == 19 && done.lifeOf fourth == 20

#guard clockwise == some true

end FabTest.PoundOfFlesh
