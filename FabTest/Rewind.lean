module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.Rewind

open Fab FabCards FabTest.CruSimulationFixtures

private def action (attacks : Bool) : CardDef := {
  id := ⟨if attacks then "Rewind attack fixture" else "Rewind action fixture"⟩
  front := {
    name := if attacks then "Rewind attack fixture" else "Rewind action fixture"
    types := [.action], subtypes := if attacks then [.attack] else []
    power := if attacks then some 3 else none
    cost := some { actionPoints := 1, resources := 1 }
    playEffect := some { body := .prim (.gainLife .controller (.const 3)) } } }

private def scenario (asResponse attacks borrowed : Bool) : Option Bool := do
  let card := action attacks
  let actor := if asResponse then opponent else payer
  let owner := if borrowed then (if asResponse then payer else opponent) else actor
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, UPR.UPR_169_B]⟩, active := some actor
    turn := 4, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority actor 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool actor { actionPoints := 1, resources := 3 }
  let s := if asResponse then s.setPool payer { resources := 3 } else s
  let (s, rewind) ← placeInHand s payer UPR.UPR_169_B
  let (s, cast) ← placeInHand s actor card
  let s := if borrowed then updateSingleObject s cast (fun object => { object with owner }) else s
  let passing : List Action := if asResponse then [⟨.player actor, .pass⟩] else []
  let ready ← runActions s (⟨.player actor, .playCard cast⟩ :: passing)
  let layer ← (ready.zone .stack).head?
  let play : Action := ⟨.player payer, .playCard rewind⟩
  if attacks then return !(legalActions ready).contains play
  let aimed ← runActions ready [play]
  let pick : Action := ⟨.player payer, .pickObjectTarget layer⟩
  let settled ← runActions aimed (pick :: passBoth)
  let returned ← (settled.zone (.player owner .hand)).find? fun id =>
    (settled.cardDefOf? id).any (·.id == card.id)
  return UPR.UPR_169_B.wfBool && (legalActions aimed).contains pick &&
    returned != cast && settled.locate layer == none && (settled.layerMeta.get? layer.n).isNone &&
    (settled.zone .stack).isEmpty && settled.lifeOf actor == 30 &&
    (settled.poolOf owner).actionPoints == (if owner == actor then 1 else 0) &&
    (settled.poolOf actor).actionPoints == (if owner == actor then 1 else 0) &&
    (settled.poolOf actor).resources == (if asResponse then 2 else 1)

#guard [false, true].all fun asResponse =>
  [false, true].all fun attacks => scenario asResponse attacks false == some true
#guard scenario true false true == some true

end FabTest.Rewind
