module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.Zyggy

open Fab FabCards FabTest.CruSimulationFixtures

private def aura : CardDef :=
  { id := ⟨"Zyggy Aura"⟩, front := {
    name := "Fixture Lightning Aura", types := [.action], subtypes := [.aura],
    supertypes := [.talent .lightning], entryCounters := [(.steam, 1)] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def zyggy (hero : CardDef) (copy : Bool) : Option Bool := do
  let flow := OMN.OMN_203
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[hero, aura, flow]⟩, active := some payer, turn := 3,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let initial := ((setup.setLife payer 30).setLife opponent 30).setPool payer { resources := 2 }
  let (state, heroId) ← placeCard initial payer .hero hero
  let state := createTokens state payer flow.id 1
  let [flowId] := state.zone (.player payer .permanent) | none
  let (state, marked) ← placeCard state payer .permanent aura
  let state := updateSingleObject state marked (·.addCounterVal OMN.holoCounter 1)
  let (state, defending) ← placeCard state payer .permanent aura
  let (state, _) ← moveObj state defending .combatChain
  let (state, original) ← if copy then
      let id : ObjId := ⟨state.nextId⟩
      some (createTokens state payer aura.id 1 (copied := some aura.front), id)
    else placeCard state payer .permanent aura
  let state := updateSingleObject state original (·.addCounterVal .steam 3)
  let action (id : ObjId) := act (.activateAbility heroId 0 (some id))
  let selecting ← runActions state [action original]
  let (paid, events) ← (step 64 selecting (act (.pickObjectTarget flowId))).toOption
  let rested ← runActions paid passBoth
  let untouched := (rested.zone (.player payer .permanent)).contains marked
  let returned := (rested.zone (.player payer .permanent)).filter (· != marked)
  return hero.wfBool && !(legalActions state).contains (action defending) &&
    !(legalActions state).contains (action marked) && !(legalActions state).contains (action flowId) &&
    (selecting.poolOf payer).resources == 2 && !(selecting.obj? heroId).any (·.tapped) &&
    (paid.poolOf payer).resources == 0 && (paid.obj? heroId).any (·.tapped) &&
    events.contains (.destroyed flowId) && (paid.obj? original).isNone && untouched &&
    if copy then (paid.zone (.player payer .banished)).isEmpty && returned.isEmpty
    else
      (paid.zone (.player payer .banished)).length == 1 && (rested.zone (.player payer .banished)).isEmpty &&
      returned.length == 1 && returned.any (fun id =>
        id != original && (rested.obj? id).any (fun obj =>
          obj.counterCount OMN.holoCounter == 1 && obj.counterCount .steam == 1)) &&
      rested.holoAuraEnteredThisTurn.contains payer

#guard zyggy OMN.OMN_001 false == some true
#guard zyggy OMN.OMN_002 true == some true

end FabTest.Zyggy
