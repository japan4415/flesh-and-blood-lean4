module

import FabCards.PRM.JDG
import FabTest.CruSimulationFixtures
meta import FabCards.PRM.JDG
meta import FabTest.CruSimulationFixtures

/-!
# Tests: Proclamation of Production searches items into the arena or discards
-/

namespace FabTest.ProductionSimulations

open Fab FabTest.CruSimulationFixtures

private def production := FabCards.PRM.JDG.JDG_019

private def itemCard : CardDef :=
  { id := ⟨"production-item"⟩
    front := { name := "Production item", types := [.action], subtypes := [.item],
               cost := some { actionPoints := 0, resources := 0 } } }

private def filler : CardDef :=
  { id := ⟨"production-filler"⟩
    front := { name := "Production filler", types := [.action], cost := some {} } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[production, itemCard, filler]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 9, actionPoints := 1 }
    |>.setPool opponent { resources := 9, actionPoints := 1 }

private def act (player : PlayerId) (kind : ActionKind) : Action := ⟨.player player, kind⟩

/-- Advance frames until the next player decision. -/
private def advanceState (s : GameState) : Option GameState := do
  let (next, _) ← (advance 64 s []).toOption
  match next.pending with
  | .chanceShuffle zone :: _ => runActions next [⟨.chance, .shuffleOrder (next.zone zone)⟩]
  | _ => some next

private def scenario : Option Bool := do
  let (s, prodId) ← placeCard board payer .weapon production
  let (s, payerItem) ← placeCard s payer .deck itemCard
  let (s, _oppItem) ← placeCard s opponent .deck itemCard
  let (s, _payerHand) ← placeInHand s payer filler
  let (s, oppCard) ← placeInHand s opponent filler
  let (st, _, frames) := execPrim s payer prodId []
    (.heroGroup (.searchItemIntoArenaForEachHero { anySubtypes := [.item], maxCost := some 1 }))
  let offered ← advanceState { st with pending := frames ++ st.pending }
  let (picked, _) ← (step 64 offered (act payer (.pickShuffleCard (some payerItem)))).toOption
  let (confirmed, _) ← (step 64 picked (act payer (.pickShuffleCard none))).toOption
  let opponentTurn ← advanceState confirmed
  let (declined, _) ← (step 64 opponentTurn (act opponent (.pickShuffleCard none))).toOption
  let done ← advanceState declined
  return (done.zone (.player payer .permanent)).length == 1 &&
    (done.zone (.player opponent .permanent)).isEmpty &&
    !(done.zone (.player opponent .hand)).contains oppCard &&
    (done.zone (.player payer .hand)).length == 1

#guard scenario == some true

end FabTest.ProductionSimulations
