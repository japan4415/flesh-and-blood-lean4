module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.SpurLocked

open Fab FabCards FabTest.CruSimulationFixtures

private def spur := HNT.HNT_255_B
private def drawCard (cost : Nat) : CardDef := {
  id := ⟨"Spur search" ++ toString cost⟩, front := {
    name := "Fixture Search", types := [.action], cost := some { resources := cost } } }
private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[spur, drawCard 4, drawCard 5]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def revealed (events : List Event) : List (PlayerId × Nat) :=
  events.filterMap fun
    | .revealedNumber player number => some (player, number)
    | _ => none

private def outcome (tie : Bool) : Option Bool := do
  let (s, action) ← placeInHand board payer spur
  let (s, valid) ← placeCard s opponent .deck (drawCard 4)
  let (s, _) ← placeCard s opponent .deck (drawCard 5)
  let choice ← runActions s (⟨.player payer, .playCard action⟩ :: passBoth)
  let first := if tie then 4 else 1
  let (waiting, beforeReveal) ← (step 64 choice ⟨.player payer, .pickMode (first - 1)⟩).toOption
  let (settled, events) ← (step 64 waiting ⟨.player opponent, .pickMode 3⟩).toOption
  let correct := if tie then settled.lifeOf opponent == 30 && settled.pending.head?.any (fun frame =>
      match frame with | .chooseShuffleCards .. => false | _ => true)
    else match settled.pending with
      | .chooseShuffleCards who 1 choices [] false (some search) :: _ =>
        who == opponent && choices == [valid] && search.reveal && search.mayFail && search.shuffleAfter &&
          settled.lifeOf opponent == 26
      | _ => false
  return spur.wfBool && (revealed beforeReveal).isEmpty && waiting.lifeOf opponent == 30 &&
    (legalActions waiting).countP (fun action => action.actor == .player opponent &&
      (match action.kind with | .pickMode _ => true | _ => false)) == 6 &&
    revealed events == [(payer, first), (opponent, 4)] && settled.lifeOf payer == 30 && correct

#guard outcome false == some true
#guard outcome true == some true

end FabTest.SpurLocked
