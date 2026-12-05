module

import FabCards.MST
import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.Supercell

open Fab FabCards FabTest.CruSimulationFixtures

private def spell := MST.MST_227_B
private def driver := DYN.DYN_112_B
private def token := EVO.EVO_234
private def construct := FabCards.DYN.Meta.DYN_092_Y_meta

private def board (resources : Nat) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[spell, driver, token, construct]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def pick (id : Option ObjId) : Action := act (.pickShuffleCard id)
private def chooseX (n : Nat) : Action := act (.pickVariableResources (some n))

private def steam (s : GameState) (id : ObjId) : Nat :=
  ((s.obj? id).map (·.counterCount .steam)).getD 0

private def variableAmount (x : Nat) : Option Bool := do
  let (s, card) ← placeInHand (board 5) payer spell
  let (s, first) ← placeCard s payer .permanent driver
  let (s, second) ← placeCard s payer .permanent driver
  let (s, third) ← placeCard s payer .permanent driver
  let (s, opposing) ← placeCard s opponent .permanent driver
  let (s, saved) ← placeCard s payer .banished construct
  let declared ← runActions s [act (.playCard card)]
  let choosing ← runActions declared [chooseX x]
  let .chooseShuffleCards owner count candidates [] false _ :: _ := choosing.pending | none
  let one ← runActions choosing [pick (some first)]
  let rest := if x == 3 then [pick (some second), pick (some third)] else [pick (some second)]
  let picked ← runActions one rest
  let (paid, events) ← (step 64 picked (pick none)).toOption
  let resolved ← runActions paid passBoth
  let new ← (resolved.zone (.player payer .permanent)).find? fun id =>
    (resolved.cardDefOf? id).any (·.id == token.id)
  let afterOption ← if x == 3 then do
      let decline ← runActions resolved [pick none]
      let moved ← runActions resolved [pick (some saved), pick none]
      let .chanceShuffle (.player player .deck) :: _ := moved.pending | none
      let done ← runActions moved [⟨.chance, .shuffleOrder (moved.zone (.player payer .deck))⟩]
      pure (player == payer && (decline.zone (.player payer .banished)).contains saved &&
        (done.zone (.player payer .deck)).any (fun id => (done.cardDefOf? id).any (·.id == construct.id)))
    else pure ((resolved.zone (.player payer .banished)).contains saved)
  return spell.wfBool && !((legalActions declared).contains (chooseX 4)) &&
    owner == payer && count == x && !(candidates.contains opposing) &&
    !(legalActions one).contains (pick (some first)) && !(legalActions one).contains (pick none) &&
    (events.countP fun | .targetedPermanent _ _ => true | _ => false) == x &&
    (paid.poolOf payer).resources == 5 - x &&
    steam resolved first == x && steam resolved second == x &&
    steam resolved third == (if x == 3 then x else 0) && steam resolved opposing == 0 &&
    steam resolved new == x && afterOption

private def zero : Option Bool := do
  let (s, card) ← placeInHand (board 0) payer spell
  let declared ← runActions s [act (.playCard card)]
  let paid ← runActions declared [chooseX 0, act .pass]
  let (resolved, events) ← (step 64 paid ⟨.player opponent, .pass⟩).toOption
  let entered ← (resolved.zone (.player payer .permanent)).head?
  return steam resolved entered == 0 && events.contains (.countersEmptied entered .steam) &&
    resolved.pendingTriggers.any (·.source == entered)

#guard variableAmount 2 == some true
#guard variableAmount 3 == some true
#guard zero == some true

end FabTest.Supercell
