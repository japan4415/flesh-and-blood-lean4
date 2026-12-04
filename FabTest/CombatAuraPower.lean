module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.CombatAuraPower

open Fab FabCards FabTest.CruSimulationFixtures

private def haboob := PEN.PEN_249_R
private def herald := PEN.PEN_177_Y
private def storm : CounterKind := .named "storm"
private def ash : CardDef := {
  id := ⟨"Combat Aura Ash"⟩, front := { name := "Fixture Ash", types := [.token], subtypes := [.ash] } }
private def attack : CardDef := {
  id := ⟨"Combat Aura Attack"⟩, front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack],
    cost := some { actionPoints := 1 }, power := some 4, defense := some 3 } }

private def board (active : PlayerId) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[haboob, herald, ash, attack]⟩, active := some active, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority active 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }

private def upkeep (declines : Bool) : Option Bool := do
  let (s, aura) ← placeCard (board opponent) payer .permanent haboob
  let s := createTokens (updateSingleObject s aura (·.addCounterVal storm 1)) payer ash.id 2
  let (starting, _) ← (advance 64 { s with pending := [.startPhaseWork opponent, .actionPhaseStart opponent] } []).toOption
  let [trigger] := starting.pendingTriggers | none
  let choosing ← runActions starting [
    ⟨.player opponent, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  let choices := if declines then [⟨.player payer, .pickMode 0⟩]
    else [⟨.player payer, .pickMode 1⟩, ⟨.player payer, .pickMode 1⟩]
  let done ← runActions choosing choices
  return haboob.wfBool &&
    if declines then (done.obj? aura).isNone && (done.zone (.player payer .permanent)).length == 2
    else (done.zone (.player payer .permanent)) == [aura] &&
      (done.obj? aura).any (fun obj => obj.counterCount storm == 2)

private def powerOnChain : Option Bool := do
  let (s, _) ← placeCard (board payer) payer .permanent haboob
  let (s, ability) ← placeInHand s payer herald
  let (s, attacker) ← placeInHand s payer attack
  let (s, defender) ← placeInHand s opponent attack
  let (s, outside) ← placeInHand s opponent attack
  let attacking ← runActions s (⟨.player payer, .playCard attacker⟩ :: passBoth ++ passBoth)
  let reaction ← runActions attacking [
    ⟨.player opponent, .defendCard defender⟩, ⟨.player opponent, .defendDone⟩]
  let base ← reaction.combat.bind CombatChain.activeLink?
  let [block] := base.defending | none
  let settled ← runActions reaction (⟨.player payer, .activateAbility ability 0⟩ :: passBoth)
  let link ← settled.combat.bind CombatChain.activeLink?
  return herald.wfBool && linkAttackPower reaction base == 3 &&
    (reaction.characteristics block).any (fun face => face.power == some 3) &&
    linkAttackPower settled link == 3 &&
    (settled.characteristics block).any (fun face => face.power == some 2 && face.defense == some 3) &&
    (settled.characteristics outside).any (fun face => face.power == some 4)

#guard upkeep false == some true
#guard upkeep true == some true
#guard powerOnChain == some true

end FabTest.CombatAuraPower
