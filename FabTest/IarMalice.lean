module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.IarMalice

open Fab FabTest.CruSimulationFixtures

private def zombie : CardDef := {
  id := ⟨"Malice test Zombie"⟩
  front := {
    name := "Malice test Zombie", types := [.action], subtypes := [.ally, .zombie],
    life := some 2, power := some 2, cost := some { actionPoints := 1 } } }

private def board (hero : CardDef) : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[hero, zombie, FabCards.IAR.IAR_090]⟩, active := some payer, turn := 5,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((state.setLife payer 30).setLife opponent 30).setPool payer { resources := 1, actionPoints := 1 }

private def playFromGraveyard (hero : CardDef) : Option Bool := do
  let (state, source) ← placeCard (board hero) payer .hero hero
  let (state, chosen) ← placeCard state payer .graveyard zombie
  let (state, sameName) ← placeCard state payer .graveyard zombie
  let (state, hidden) ← placeCard state payer .graveyard zombie
  let state := updateSingleObject state hidden (fun object => { object with faceDown := true })
  let action (id : ObjId) : Action := ⟨.player payer, .activateAbility source 0 (some id)⟩
  let resolved ← runActions state (action chosen :: passBoth)
  let used ← runActions resolved [⟨.player payer, .playCard chosen⟩]
  return hero.wfBool && !(legalActions state).contains (action hidden) &&
    (resolved.obj? source).any (·.tapped) && (resolved.poolOf payer).resources == 0 &&
    (resolved.poolOf payer).actionPoints == 1 && canPlayCard resolved payer chosen &&
    !canPlayCard resolved payer sameName && !canPlayCard resolved.finishTurnEffects payer chosen &&
    (used.zone .stack).length == 1 && used.locate sameName == some (.player payer .graveyard)

private def death (owner : PlayerId) (invalidated : Bool) (reduceLife : Bool) : Option Bool := do
  let hero := FabCards.IAR.IAR_053
  let (state, _) ← placeCard (board hero) payer .hero hero
  let (state, victim) ← placeCard state owner .permanent zombie
  let state := updateSingleObject state victim (fun object =>
    { object with controller := payer, life := some (if reduceLife then 0 else 2) })
  let processed ← if reduceLife then
    some (processGameStateWithDeaths state)
  else
    ((advance 64 { state with pending := [.run opponent victim false [] [.prim (.destroy .self_)]] } []).toOption)
      |>.map Prod.fst
  let [grave] := processed.zone (.player owner .graveyard) | none
  let [trigger] := processed.pendingTriggers | none
  let ready ← if invalidated then (moveObj processed grave (.player owner .hand)).map Prod.fst else some processed
  let (ready, _) ← (advance 64 { ready with pending := [.flushTriggers, .resolveStack] } []).toOption
  let done ← runActions ready [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  let cards := done.zone (.player owner .banished)
  let banished := cards.any fun id => (done.obj? id).any (·.faceDown)
  let corpse := (done.zone (.player payer .banished)).any fun id =>
    (done.cardDefOf? id).any (·.id == FabCards.IAR.IAR_090.id)
  return banished == !invalidated && corpse

#guard playFromGraveyard FabCards.IAR.IAR_053 == some true
#guard playFromGraveyard FabCards.IAR.IAR_054 == some true
#guard death payer false false == some true
#guard death opponent false true == some true
#guard death opponent true true == some true

end FabTest.IarMalice
