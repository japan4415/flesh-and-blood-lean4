module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.PitchAndGraveyardRewards

open Fab FabCards FabTest.CruSimulationFixtures

private def gold := DYN.DYN_243
private def filler (strip : ColorStrip) (pitch : Nat) : CardDef :=
  { id := ⟨"Fixture " ++ reprStr strip⟩
    front := { name := "Fixture filler", types := [.action], color := some strip, pitch := some pitch } }
private def blue := filler .blue 3
private def red := filler .red 1
private def yellow := filler .yellow 2
private def victim : CardDef :=
  { id := ⟨"Fixture Ally"⟩
    front := {
      name := "Fixture Ally", types := [.action], subtypes := [.ally]
      life := some 3, power := some 2, cost := some { actionPoints := 1, resources := 3 } } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨gold :: blue :: red :: yellow :: victim :: cards⟩,
    turn := 5, phase := .actionPhase, active := some payer, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 9 }

private def tides (top : CardDef) : Option Bool := do
  let card := SEA.SEA_148_B
  let (s, aura) ← placeCard (board [card]) payer .permanent card
  let (s, last) ← placeCard s payer .deck yellow
  let (s, pitched) ← placeCard s payer .deck top
  let starting := { s with
    phase := .startPhase
    pending := [.startPhaseWork payer, .actionPhaseStart payer, .priority payer 0] }
  let (start, _) ← (advance 64 starting []).toOption
  let [trigger] := start.pendingTriggers | none
  let done ← runActions start [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let deck := done.zone (.player payer .deck)
  let returned := (deck.getLast?.bind done.cardDefOf?).any (·.id == card.id)
  return returned == (top.front.color == some .blue) && deck.head? == some last &&
    done.locate aura == none && done.locate pitched == none &&
    (done.zone (.player payer .pitch)).any (fun id => (done.cardDefOf? id).any (·.id == top.id))

#guard [blue, red].all fun top => tides top == some true

private def scooba (accept : Bool) : Option Bool := do
  let card := SEA.SEA_061_Y
  let (s, source) ← placeCard (board [card]) payer .permanent card
  let (s, other) ← placeCard s opponent .deck blue
  let (s, preferred) ← placeCard s opponent .graveyard yellow
  let (s, decoy) ← placeCard s payer .graveyard red
  let (s, hidden) ← placeCard s payer .graveyard yellow
  let s := concealCards s [hidden]
  let ready ← runActions s (act (.activateAbility source 0) :: passBoth)
  let choosing ← resolveSingleTrigger ready
  let .chooseShuffleCards chooser 1 choices _ _ _ :: _ := choosing.pending | none
  let actions := (if accept then [act (.pickShuffleCard (some preferred))] else []) ++ [act (.pickShuffleCard none)]
  let done ← runActions choosing actions
  let deck := done.zone (.player opponent .deck)
  return chooser == payer && choices == [preferred] && deck.head? == some other &&
    (deck.getLast?.bind done.cardDefOf?).any (·.id == yellow.id) == accept &&
    (done.zone (.player payer .graveyard)).contains decoy &&
    (done.zone (.player payer .graveyard)).contains hidden &&
    done.controlledGoldCount payer == (if accept then 1 else 0)

#guard [true, false].all fun accept => scooba accept == some true

private def midas : Option Bool := do
  let card := SEA.SEA_188_Y
  let (s, target) ← placeCard (board [card]) opponent .permanent victim
  let (s, other) ← placeCard s payer .permanent victim
  let (s, held) ← placeInHand s payer card
  let done ← runActions s ([act (.playCard held), act (.pickObjectTarget target)] ++ passBoth)
  return done.locate target == none && done.locate other == some (.player payer .permanent) &&
    done.controlledGoldCount payer == 0 &&
    done.controlledGoldCount opponent == 3 &&
    done.objectsCreatedThisTurn.contains (opponent, gold.id)

#guard midas == some true

private def goldfin (zone : ZoneKind) : Option Bool := do
  let card := SEA.SEA_093
  let (s, id) ← placeCard (board [card]) payer zone card
  let destination := Zone.player payer .graveyard
  let (done, current) ← moveRuleObj s id destination .top false
  return done.locate current == some (.player payer .outside) && (done.zone destination).isEmpty &&
    !(s.characteristics id).any (fun chars => chars.keywords.contains .ephemeral)

#guard [.hand, .arsenal, .deck].all fun zone => goldfin zone == some true

end FabTest.PitchAndGraveyardRewards
