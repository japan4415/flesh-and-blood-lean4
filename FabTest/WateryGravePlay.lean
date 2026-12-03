module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.WateryGravePlay

open Fab FabCards FabTest.CruSimulationFixtures

private def gravy := SEA.SEA_044
private def compass := SEA.SEA_045
private def ally := SEA.SEA_059_Y
private def gold := DYN.DYN_243
private def colored (strip : ColorStrip) : CardDef :=
  { id := ⟨"Fixture " ++ reprStr strip⟩
    front := { name := "Fixture filler", types := [.action], color := some strip } }

private def blue := colored .blue
private def yellow := colored .yellow
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def board (hero : CardDef := gravy) : Option (GameState × ObjId) :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[hero, compass, ally, gold, blue, yellow]⟩,
    phase := .actionPhase, active := some payer, turnOrder := [payer, opponent],
    pending := [.priority payer 0], turn := 4 }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 4 }
  placeCard s payer .hero hero

private def permission (color : ColorStrip) (owner : PlayerId) (hiddenEntry : Bool) : Option Bool := do
  let (s, _) ← board
  let (s, wet) ← placeCard s payer .graveyard ally
  let (s, hidden) ← placeCard s payer .graveyard ally
  let (s, wrong) ← placeCard s opponent .graveyard ally
  let s := concealCards s [hidden]
  let (s, hand) ← placeInHand s owner (colored color)
  let (entered, grave) ← moveObj s hand (.player owner .graveyard) .top hiddenEntry
  let (prepared, _) ← moveObj entered grave (.player owner .deck) .top true
  let allowed := color == .blue && owner == payer && !hiddenEntry
  return (legalActions prepared).contains (act (.playCard wet)) == allowed &&
    !(legalActions prepared).contains (act (.playCard hidden)) &&
    !(legalActions prepared).contains (act (.playCard wrong))

#guard [.blue, .yellow].all fun strip => [payer, opponent].all fun owner => [true, false].all fun hidden =>
  permission strip owner hidden == some true

private def firstPlay (hasCompass : Bool) : Option Bool := do
  let (s, _) ← board
  let s ← if hasCompass then (placeCard s payer .weapon compass).map Prod.fst else some s
  let (s, first) ← placeCard s payer .graveyard ally
  let (s, second) ← placeCard s payer .graveyard ally
  let (s, coloredCard) ← placeInHand s payer blue
  let (ready, _) ← moveObj s coloredCard (.player payer .graveyard) .top false
  let firstDone ← runActions ready (act (.playCard first) :: passBoth)
  let secondDone ← runActions firstDone (act (.playCard second) :: passBoth)
  let expected := if hasCompass then 3 else 2
  return (firstDone.poolOf payer).actionPoints == expected &&
    (secondDone.poolOf payer).actionPoints == expected - 1 &&
    secondDone.playedWateryGraveFromGraveyardThisTurn == [payer] &&
    controlledPermanentCount secondDone payer ally.id == 2

#guard [true, false].all fun equipped => firstPlay equipped == some true

private def compassInResponse (remove : Bool) : Option Bool := do
  let (s, _) ← board
  let (s, source) ← placeCard s payer (if remove then .weapon else .inventory) compass
  let (s, first) ← placeCard s payer .graveyard ally
  let (s, coloredCard) ← placeInHand s payer blue
  let (ready, _) ← moveObj s coloredCard (.player payer .graveyard) .top false
  let played ← runActions ready [act (.playCard first)]
  let (changed, _) ← if remove then some (destroyManyObjs played [source])
    else moveObj played source (.player payer .weapon) |>.map (fun (state, _) => (state, []))
  let done ← runActions changed passBoth
  return (done.poolOf payer).actionPoints == (if remove then 2 else 3)

#guard [true, false].all fun remove => compassInResponse remove == some true

private def rummage (hero : CardDef) : Option Bool := do
  let (s, source) ← board hero
  let (s, _) ← placeInHand s payer yellow
  let (s, _) ← placeCard s payer .deck blue
  let (s, target) ← placeCard s payer .graveyard ally
  let s := createTokens s payer gold.id 1
  let [payment] := s.zone (.player payer .permanent) | none
  let ready ← runActions s ([act (.activateAbility source 1), act (.pickObjectTarget payment)] ++ passBoth)
  let blueCard ← (ready.zone (.player payer .hand)).find? fun id =>
    (ready.cardDefOf? id).any (·.id == blue.id)
  let done ← runActions ready [act (.pickDiscardCard blueCard)]
  return (done.obj? source).any (·.tapped) && done.controlledGoldCount payer == 0 &&
    (legalActions done).contains (act (.playCard target)) &&
    (done.zone (.player payer .hand)).length == 1

#guard [SEA.SEA_043, SEA.SEA_044].all fun hero => rummage hero == some true

private def look : Option Bool := do
  let (s, _) ← board
  let (s, source) ← placeCard s payer .weapon compass
  let (s, top) ← placeCard s payer .deck blue
  let choosing ← runActions s (act (.activateAbility source 0) :: passBoth)
  let .chooseShuffleCards player _ _ _ _ (some info) :: _ := choosing.pending | none
  let done ← runActions choosing [act (.pickShuffleCard none)]
  return player == payer && info.viewedCards == some [top] && !info.reveal &&
    done.zone (.player payer .deck) == [top] && (done.obj? source).any (·.tapped)

#guard look == some true

end FabTest.WateryGravePlay
