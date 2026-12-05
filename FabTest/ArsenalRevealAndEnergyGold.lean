module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.ArsenalRevealAndEnergyGold

open Fab FabCards FabTest.CruSimulationFixtures

private def third : PlayerId := ⟨2⟩

private def item (name : String) (color : ColorStrip) : CardDef :=
  { id := ⟨name⟩
    front := { name, color := some color, types := [.action], subtypes := [.item] } }

private def hero : CardDef :=
  { id := ⟨"Energy Gold test hero"⟩
    front := { name := "Energy Gold test hero", types := [.hero], life := some 40, intellect := some 4 } }

private def board (card : CardDef) (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := { format := .upf, mode := .upf 3 }, cards := ⟨card :: hero :: DYN.DYN_243 :: cards⟩
    active := some payer, turn := 4, phase := .actionPhase
    turnOrder := [payer, opponent, third], pending := [.priority payer 0] }
  let s := ((s.setLife payer 40).setLife opponent 40).setLife third 40
  s.setPool payer { resources := 10, actionPoints := 3 }

private def passAll : List Action := passBoth ++ [⟨.player third, .pass⟩]

private def act (action : ActionKind) : Action := ⟨.player payer, action⟩

private def arm (s : GameState) (player : PlayerId) (card : CardDef) (hidden : Bool) :
    Option (GameState × ObjId) := do
  let (s, id) ← placeCard s player .arsenal card
  return (updateSingleObject s id (fun object => { object with faceDown := hidden }), id)

private def chests (yellow hidden : Bool) : Option Bool := do
  let card := PEN.PEN_170_Y
  let red := item "Red test card" .red
  let other := item "Color of the third arsenal" (if yellow then .yellow else .blue)
  let (s, yours) ← arm (board card [red, other]) payer red true
  let (s, theirs) ← arm s opponent red true
  let (s, remote) ← arm s third other hidden
  let (s, id) ← placeInHand s payer card
  let almost ← runActions s (act (.playCard id) :: passBoth)
  let (done, events) ← (step 64 almost ⟨.player third, .pass⟩).toOption
  let exposed := events.filterMap fun
    | .madePublic player object _ => some (player, object)
    | _ => none
  let expected := [(payer, yours), (opponent, theirs)] ++ (if hidden then [(third, remote)] else [])
  return card.wfBool && exposed == expected &&
    [yours, theirs, remote].all (fun id => (done.obj? id).any (!·.faceDown)) &&
    [payer, opponent, third].all (fun player => (done.zone (.player player .arsenal)).length == 1) &&
    controlledPermanentCount done payer DYN.DYN_243.id == (if yellow then 2 else 0) &&
    done.poolOf payer == { resources := 9, actionPoints := 3 }

#guard [false, true].all fun yellow => [false, true].all fun hidden => chests yellow hidden == some true

private def withEnergy (s : GameState) (cont : PlayerId) (card : CardDef) (count : Nat) :
    Option (GameState × ObjId) := do
  let (s, id) ← placeCard s cont .permanent card
  return (updateSingleObject s id (fun object => (object.addCounterVal .energy count).addCounterVal .steam 1), id)

private def currency (count : Nat) (retargets : Bool) : Option Bool := do
  let card := PEN.PEN_323_B
  let target := item "Candidate with energy" .blue
  let (s, own) ← withEnergy (board card [target]) payer target 1
  let (s, first) ← withEnergy s opponent target 2
  let (s, remote) ← withEnergy s third target count
  let (s, remoteHero) ← placeCard s third .hero hero
  let (s, id) ← placeInHand s payer card
  let selecting ← runActions s [act (.playCard id)]
  let choose (object : ObjId) := act (.pickObjectTarget object)
  let stacked ← runActions selecting [choose remote]
  let changed := if retargets then
      updateSingleObject stacked remote (fun object => { object with controller := payer })
    else stacked
  let done ← runActions changed passAll
  let choices := legalActions selecting
  return card.wfBool && !choices.contains (choose own) && !choices.contains (choose remoteHero) &&
    choices.contains (choose first) && choices.contains (choose remote) &&
    (done.obj? own).any (fun object => object.counterCount .energy == 1) &&
    (done.obj? first).any (fun object => object.counterCount .energy == 2) &&
    (done.obj? remote).any (fun object =>
      object.counterCount .energy == (if retargets then count else 0) && object.counterCount .steam == 1) &&
    controlledPermanentCount done payer DYN.DYN_243.id == (if retargets then 0 else count)

#guard [0, 3].all fun count => [false, true].all fun retargets => currency count retargets == some true

end FabTest.ArsenalRevealAndEnergyGold
