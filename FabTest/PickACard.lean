module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.PickACard

open Fab FabCards FabTest.CruSimulationFixtures

private def heldCard (name : String) : CardDef := {
  id := ⟨"Pick a Card fixture " ++ name⟩
  front := { name, types := [.action] } }

private def guess := heldCard "Fixture Guess"
private def other := heldCard "Fixture Other"

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def start (card : CardDef) : Option GameState := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, guess, other, EVR.EVR_195]⟩, active := some payer
    turn := 4, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  return ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def play (s : GameState) (card : CardDef) : Option GameState := do
  let (s, held) ← placeInHand s payer card
  let declaring ← runActions s [act (.playCard held)]
  if (legalActions declaring).contains (act (.pickHeroTarget payer)) then none else
  runActions declaring (act (.pickHeroTarget opponent) :: passBoth)

private def nameCard (s : GameState) (name : String) : Option (GameState × List Event) := do
  let .chooseModal chooser _ _ _ choices _ :: _ := s.pending | none
  if chooser != payer then none else
  let index ← choices.findIdx? fun
    | .prim (.randomHandMove _ _ (.guessNamedCard _ (.declareName candidate)) _) => candidate == name
    | _ => false
  (step 64 s (act (.pickMode index))).toOption

private def sample (state : GameState × List Event) (id : ObjId) :
    Option (GameState × List Event) := do
  let (s, earlier) := state
  let .chanceEffect _ _ _ _ choices :: _ := s.pending | none
  let index ← choices.findIdx? fun
    | .prim (.randomHandMove _ _ (.guessNamedCard _ (.reveal _ card)) _) => card == id
    | _ => false
  let (next, events) ← (step 64 s ⟨.chance, .pickMode index⟩).toOption
  return (next, earlier ++ events)

private def scenario (card : CardDef) (number : Nat) : Option Bool := do
  let ready ← start card
  let (s, hit) ← placeInHand ready opponent guess
  let (s, miss) ← placeInHand s opponent other
  let seen ← play s card
  let .chooseShuffleCards observer 0 [] [] false (some view) :: _ := seen.pending | none
  let naming ← runActions seen [act (.pickShuffleCard none)]
  let chosen ← nameCard naming guess.front.name
  let (result, events) ← (miss :: List.replicate (number - 1) hit).foldlM sample chosen
  return card.wfBool && observer == payer && view.viewedCards == some [miss, hit] &&
    (legalActions seen).contains (act (.pickShuffleCard none)) &&
    !(legalActions seen).contains ⟨.player opponent, .pickShuffleCard none⟩ &&
    events.count (.namedCard payer guess.front.name) == 1 &&
    events.count (.revealed payer miss other.id) == 1 &&
    events.count (.revealed payer hit guess.id) == number - 1 &&
    result.zone (.player opponent .hand) == [miss, hit] &&
    controlledPermanentCount result payer EVR.EVR_195.id == number - 1 &&
    (result.poolOf payer).actionPoints == 1

private def empty : Option Bool := do
  let card := EVR.EVR_169_B
  let s ← start card
  let naming ← play s card
  let (result, events) ← nameCard naming guess.front.name
  return events.contains (.namedCard payer guess.front.name) &&
    !events.any (fun | .revealed .. => true | _ => false) &&
    controlledPermanentCount result payer EVR.EVR_195.id == 0 &&
    (result.poolOf payer).actionPoints == 1

#guard scenario EVR.EVR_167_R 4 == some true
#guard scenario EVR.EVR_168_Y 3 == some true
#guard scenario EVR.EVR_169_B 2 == some true
#guard empty == some true

end FabTest.PickACard
