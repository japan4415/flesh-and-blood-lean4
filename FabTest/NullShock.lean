module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.NullShock

open Fab FabCards FabTest.CruSimulationFixtures

private def nullShock := ROS.ROS_023_Y
private def comet := ROS.ROS_024_R

private def hero : CardDef := {
  id := ⟨"Null fixture hero"⟩
  front := { name := "Test Hero", types := [.hero], life := some 30 } }

private def instant : CardDef := {
  id := ⟨"Null fixture instant"⟩
  front := {
    name := "Test Instant", types := [.instant], cost := some { resources := 2 },
    playEffect := some { body := .prim (.gainLife .controller (.const 5)) } } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def opposing (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board (active : PlayerId := payer) : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[nullShock, hero, instant, comet]⟩,
    turn := 4, active := some active, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority active 0] }
  (((state.setLife payer 30).setLife opponent 30).setPool payer { resources := 5, actionPoints := 1 })
    |>.setPool opponent { resources := 8, actionPoints := 1 }

private def passPriority (s : GameState) : Option GameState := do
  let pass ← (legalActions s).find? (·.kind == .pass)
  runActions s [pass]

private def resolve (s : GameState) : Option GameState := passPriority s >>= passPriority

private def withArcane (s : GameState) (source : ObjId) (amount : Nat) : GameState :=
  { s with arcaneDamageThisTurn := [
    { controller := payer, source, target := opponent, amount },
    { controller := payer, source, target := payer, amount := 5 }] }

private def withInstant (melded : Bool) (history : Nat) : Option Bool := do
  let (s, source) ← placeCard board payer .hero hero
  let (s, target) ← placeCard s opponent .hero hero
  let (s, counter) ← placeInHand (withArcane s source history) payer nullShock
  let (s, victim) ← placeInHand s opponent instant
  let offered ← runActions s [act .pass, opposing (.playCard victim), opposing .pass]
  let [layer] := offered.zone .stack | none
  let offered := { offered with activeEffects := [{
    id := offered.nextTimestamp, source, controller := payer, target := .obj layer
    op := .subCostRes 2, timestamp := ⟨offered.nextTimestamp⟩ }] }
  let cast ← runActions offered [act (.playCard counter false (if melded then .both else .left))]
  let started ← if melded then runActions cast [act (.pickObjectTarget target)] else some cast
  let paid ← runActions started [act (.pickObjectTarget layer)]
  let first ← resolve paid
  let nullResolved ← if melded then resolve first else some first
  let negated := 2 < history + (if melded then 1 else 0)
  let final ← if negated then some nullResolved else resolve nullResolved
  return nullShock.wfBool && nullResolved.locate layer == (if negated then none else some .stack) &&
    final.lifeOf opponent == (30 - (if melded then 1 else 0) + (if negated then 0 else 5))

private def withMeldedTarget (rightResolved : Bool) : Option Bool := do
  let (s, target) ← placeCard (board opponent) payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  let (s, counter) ← placeInHand (withArcane s target 3) payer nullShock
  let (s, victim) ← placeInHand s opponent comet
  let announced ← runActions s [opposing (.playCard victim false .both),
    opposing (.pickObjectTarget target), opposing (.pickObjectTarget target)]
  let [layer] := announced.zone .stack | none
  let afterRight ← if rightResolved then resolve announced else some announced
  let offered ← passPriority afterRight
  let paid ← runActions offered [act (.playCard counter), act (.pickObjectTarget layer)]
  let result ← resolve paid
  return result.locate layer == none && (result.zone .stack).isEmpty &&
    result.lifeOf payer == (if rightResolved then 29 else 30) && (result.poolOf opponent).actionPoints == 0

#guard withInstant false 2 == some true
#guard withInstant false 3 == some true
#guard withInstant true 2 == some true
#guard withInstant true 1 == some true
#guard withMeldedTarget false == some true
#guard withMeldedTarget true == some true

end FabTest.NullShock
