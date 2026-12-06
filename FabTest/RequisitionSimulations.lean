module

import FabCards.PRM.JDG
import FabTest.CruSimulationFixtures
meta import FabCards.PRM.JDG
meta import FabTest.CruSimulationFixtures

/-!
# Tests: Proclamation of Requisition grants control of an opponent's chosen item
-/

namespace FabTest.RequisitionSimulations

open Fab FabTest.CruSimulationFixtures

private def procl := FabCards.PRM.JDG.JDG_003

private def itemCard : CardDef :=
  { id := ⟨"requisition-item"⟩
    front := { name := "Requisition item", types := [.action], subtypes := [.item] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[procl, itemCard]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 9, actionPoints := 2 }

/-- The opponent chooses which of its two items the controller gains. -/
private def scenario : Option Bool := do
  let (s, proclId) ← placeCard board payer .weapon procl
  let (s, first) ← placeCard s opponent .permanent itemCard
  let (s, second) ← placeCard s opponent .permanent itemCard
  let (choosing, _) := interpRunStep s payer proclId false []
    [.opponentsChoosePermanentToSteal { anySubtypes := [.item, .landmark] }] []
  let picked ← runActions choosing [⟨.player opponent, .pickMode 0⟩]
  let (done, _) ← (advance 64 picked []).toOption
  return (done.obj? second).any (·.controller == payer) &&
    (done.obj? first).any (·.controller == opponent)

#guard scenario == some true#guard scenario == some true

end FabTest.RequisitionSimulations
