module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.DeclaredFrozenAllies

open Fab FabCards FabTest.CruSimulationFixtures

private def ally : CardDef :=
  { id := ⟨"put-on-ice-fixture-ally"⟩
    front := { name := "Fixture ally", types := [.action], subtypes := [.ally], life := some 2 } }

private def witness : CardDef :=
  { id := ⟨"put-on-ice-fixture-draw"⟩
    front := { name := "Fixture deck card", types := [.action], defense := some 3 } }

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, ally, witness]⟩, active := some payer,
      turnOrder := [payer, opponent], turn := 5, phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def target (id : Option ObjId) : Action := act (.pickShuffleCard id)

private def putOnIce (card : CardDef) (count : Nat) (arsenal : Bool) (removeBeforeResolve : Bool) :
    Option Bool := do
  let (s, first) ← placeCard (board card) payer .permanent ally
  let (s, second) ← placeCard s opponent .permanent ally
  let (s, third) ← placeCard s opponent .permanent ally
  let (s, spared) ← placeCard s opponent .permanent ally
  let (s, concealed) ← placeCard s opponent .permanent ally
  let (s, _) ← placeCard s payer .deck witness
  let (s, spell) ← placeCard s payer (if arsenal then .arsenal else .hand) card
  let s := updateSingleObject s concealed (fun obj => { obj with faceDown := true })
  let started ← runActions s [act (.playCard spell)]
  let id ← (started.zone .stack).head?
  let selected := [first, second, third].take count
  let offered := legalActions started
  let choosing ← runActions started (selected.map fun id => target (some id))
  let canRepeat := selected.any (fun id => (legalActions choosing).contains (target (some id)))
  let canChooseFourth := (legalActions choosing).contains (target (some spared))
  let paid ← runActions choosing [target none]
  let resolution := if removeBeforeResolve && selected.contains first then (destroyObject paid first).1 else paid
  let settled ← runActions resolution passBoth
  let away := ({ settled with active := some opponent, turn := settled.turn + 1 }).startTurnEffects
  let next := ({ away with active := some payer, turn := away.turn + 1 }).startTurnEffects
  let shouldFreeze (id : ObjId) := selected.contains id && !(removeBeforeResolve && id == first)
  let drawn := (settled.zone (.player payer .hand)).any (fun id => (settled.cardDefOf? id).any (·.id == witness.id))
  return card.wfBool && [first, second, third, spared].all (fun id => offered.contains (target (some id))) &&
    !(offered.contains (target (some concealed))) && !canRepeat && canChooseFourth == (count < 3) &&
    (paid.layerMeta.get? id.n).any (·.playLivingTargets == selected) &&
    [first, second, third, spared, concealed].all
      (fun obj => settled.isFrozen obj == shouldFreeze obj && away.isFrozen obj == shouldFreeze obj && !next.isFrozen obj) &&
    drawn == arsenal && (settled.poolOf payer).actionPoints == 3 && (settled.poolOf payer).resources == 2

#guard [PEN.PEN_234_R, PEN.PEN_235_Y, PEN.PEN_236_B].all fun card =>
  [0, 1, 2, 3].all fun count => [false, true].all fun arsenal =>
    [false, true].all fun removed => putOnIce card count arsenal removed == some true

private def noAllies : Option Bool := do
  let card := PEN.PEN_234_R
  let (s, spell) ← placeInHand (board card) payer card
  let paid ← runActions s [act (.playCard spell)]
  let done ← runActions paid passBoth
  return (done.poolOf payer).resources == 2 && (done.poolOf payer).actionPoints == 3 &&
    done.activeEffects.isEmpty

#guard noAllies == some true

end FabTest.DeclaredFrozenAllies
