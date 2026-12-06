module

import FabCards.PRM.JDG
import FabTest.CruSimulationFixtures
import Fab.Engine.Step
meta import FabCards.PRM.JDG
meta import FabTest.CruSimulationFixtures
meta import Fab.Engine.Step

/-!
# Tests: Theryon observes a foreign destruction and makes the other hero destroy a permanent
-/

namespace FabTest.TheryonSimulations

open Fab FabTest.CruSimulationFixtures

private def theryon := FabCards.PRM.JDG.JDG_006

private def permanentCard : CardDef :=
  { id := ⟨"theryon-permanent"⟩
    front := { name := "Theryon permanent", types := [.action], subtypes := [.item] } }

private def act (player : PlayerId) (kind : ActionKind) : Action := ⟨.player player, kind⟩

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[theryon, permanentCard]⟩, active := some opponent, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority opponent 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 9, actionPoints := 1 }
    |>.setPool opponent { resources := 9, actionPoints := 1 }

private def advanceState (s : GameState) : Option GameState :=
  (advance 64 s []).toOption.map Prod.fst

/-- The opponent destroying a card the controller owns queues Theryon's once-per-turn trigger. -/
private def dispatchScenario : Option Bool := do
  let (s, theryonId) ← placeCard board payer .hero theryon
  let (s, victim) ← placeCard s payer .permanent permanentCard
  let (s, _own) ← placeCard s opponent .permanent permanentCard
  let before := { s with pending := [.run opponent ⟨0⟩ false [] [.prim (.destroy (.declared victim))]] }
  let (_, triggers) := recordAttributedDestructions before s [.destroyed victim]
  return triggers.any fun (trigger, _) => trigger.source == theryonId

/-- The opposing hero chooses which of their permanents to destroy. -/
private def bodyScenario : Option Bool := do
  let (s, _theryonId) ← placeCard board payer .hero theryon
  let (s, _first) ← placeCard s opponent .permanent permanentCard
  let (s, _second) ← placeCard s opponent .permanent permanentCard
  let (st, _, frames) := execPrim s payer ⟨0⟩ []
    (.heroGroup (.opposingHeroDestroysChosenPermanent { excludeTypes := [.hero] }))
  let offered ← advanceState { st with pending := frames ++ st.pending }
  let chosen ← runActions offered [act opponent (.pickMode 0)]
  let done ← advanceState chosen
  return (done.zone (.player opponent .permanent)).length == 1

#guard dispatchScenario == some true
#guard bodyScenario == some true

end FabTest.TheryonSimulations
