module

import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.CallForBackup

open Fab FabTest.CruSimulationFixtures
open FabCards.MPG

private def attack (code : String) (name : String) : CardDef :=
  { id := ⟨code⟩
    front := {
      name, types := [.action], subtypes := [.attack]
      cost := some { actionPoints := 1 }, power := some 6, defense := some 3 } }

private def incoming := attack "Call for Backup incoming fixture" "Incoming attack"
private def first := attack "Call for Backup first fixture" "First attack"
private def duplicate := attack "Call for Backup duplicate fixture" "First attack"
private def second := attack "Call for Backup second fixture" "Second attack"

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[MPG_126_R, incoming, first, duplicate, second]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent]
    phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 1 }

private def scenario (hasPair banishFirst : Bool) : Option Bool := do
  let (s, cast) ← placeInHand board payer incoming
  let (s, defender) ← placeInHand s opponent MPG_126_R
  let (s, graveFirst) ← placeCard s opponent .graveyard first
  let (s, graveDuplicate) ← placeCard s opponent .graveyard duplicate
  let (s, _) ← if hasPair then placeCard s opponent .graveyard second else some (s, ⟨0⟩)
  let ready ← runActions s (⟨.player payer, .playCard cast⟩ :: passBoth ++ passBoth)
  let defended ← runActions ready [⟨.player opponent, .defendCard defender⟩, ⟨.player opponent, .defendDone⟩]
  let choosing ← resolveSingleTrigger defended
  let .chooseModal controller _ _ _ options none :: _ := choosing.pending | none
  let firstIndex ← options.findIdx? fun
    | .chooseGraveyardSplit _ (some id) => id == graveFirst
    | _ => false
  let fromFirst ← runActions choosing [⟨.player opponent, .pickMode firstIndex⟩]
  let settled ← if hasPair then do
    let .chooseModal _ _ _ _ [_, _] (some chooser) :: _ := fromFirst.pending | none
    if chooser != payer then none else
      runActions fromFirst [⟨.player payer, .pickMode (if banishFirst then 0 else 1)⟩]
    else some fromFirst
  let [banished] := settled.zone (.player opponent .banished) | none
  let expectedBanished := if !hasPair || banishFirst then first.id else second.id
  let expectedTop := if hasPair then some (if banishFirst then second.id else first.id) else none
  let deckTop := ((settled.zone (.player opponent .deck)).head?.bind settled.cardDefOf?).map (·.id)
  return MPG_126_R.wfBool && controller == opponent &&
    (settled.cardDefOf? banished).map (·.id) == some expectedBanished && deckTop == expectedTop &&
    settled.locate graveDuplicate == some (.player opponent .graveyard)

#guard scenario false true == some true
#guard [false, true].all fun banishFirst => scenario true banishFirst == some true

end FabTest.CallForBackup
