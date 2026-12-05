module

import FabCards.MST
import FabCards.MON
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabCards.MON
meta import FabTest.CruSimulationFixtures

namespace FabTest.TenThousandYearReunion

open Fab FabCards FabTest.CruSimulationFixtures

private def reunion := MST.MST_131_R
private def aura := MON.MON_104
private def other : CardDef := {
  id := ⟨"Reunion Item Fixture"⟩, front := { name := "Reunion Item", types := [.action], subtypes := [.item] } }

private def board (resources : Nat := 0) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[reunion, aura, other]⟩, active := some payer
    turn := 3, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def pick (id : ObjId) : Action := act (.pickObjectTarget id)

private def putCounters (s : GameState) (id : ObjId) (count : Nat) : GameState :=
  updateSingleObject s id (·.addCounterVal .plusOnePower count)

private def counterPayment : Option Bool := do
  let (s, card) ← placeInHand (board 0) payer reunion
  let (s, first) ← placeCard s payer .permanent aura
  let (s, second) ← placeCard s payer .permanent aura
  let (s, enemy) ← placeCard s opponent .permanent aura
  let (s, item) ← placeCard s payer .permanent other
  let s := putCounters (putCounters (putCounters (putCounters s first 2) second 2) enemy 3) item 3
  let declaring ← runActions s [act (.playCard card)]
  let choosing ← runActions declaring [act (.pickMay true)]
  let cancelled ← runActions choosing [pick first, act .cancelPlay]
  let spending ← runActions choosing [pick first, pick first]
  let paid ← runActions spending [pick second]
  let resolved ← runActions paid passBoth
  let entered ← (resolved.zone (.player payer .permanent)).find? fun id =>
    (resolved.cardDefOf? id).any (·.id == reunion.id)
  let object ← resolved.obj? entered
  return reunion.wfBool &&
    !(legalActions choosing).contains (pick enemy) && !(legalActions choosing).contains (pick item) &&
    !(legalActions spending).contains (pick first) && (legalActions spending).contains (pick second) &&
    (cancelled.zone (.player payer .hand)).contains card &&
    (cancelled.obj? first).any (fun obj => obj.counterCount .plusOnePower == 2) &&
    (paid.obj? first).any (fun obj => obj.counterCount .plusOnePower == 0) &&
    (paid.obj? second).any (fun obj => obj.counterCount .plusOnePower == 1) &&
    (paid.poolOf payer).resources == 0 && (paid.poolOf payer).actionPoints == 0 &&
    resolved.auraWardValue? object reunion.front entered == some 10

private def ordinaryPayment : Option Bool := do
  let (s, card) ← placeInHand (board 8) payer reunion
  let (s, donor) ← placeCard s payer .permanent aura
  let ordinary ← runActions (putCounters s donor 2) [act (.playCard card)]
  let declaring ← runActions (putCounters s donor 3) [act (.playCard card)]
  let paid ← runActions declaring [act (.pickMay false)]
  return !(legalActions ordinary).contains (act (.pickMay true)) && (paid.poolOf payer).resources == 0 &&
    (paid.obj? donor).any (fun obj => obj.counterCount .plusOnePower == 3)

#guard counterPayment == some true
#guard ordinaryPayment == some true

end FabTest.TenThousandYearReunion
