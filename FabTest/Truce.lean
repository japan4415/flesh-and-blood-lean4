module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.Truce

open Fab FabCards FabTest.CruSimulationFixtures

private def truce := ROS.ROS_219_B
private def third : PlayerId := ⟨2⟩

private def hero : CardDef := {
  id := ⟨"Truce fixture hero"⟩
  front := { name := "Test Hero", types := [.hero], life := some 30 } }

private def attack : CardDef := {
  id := ⟨"Truce fixture attack"⟩
  front := {
    name := "Test Attack", types := [.action], subtypes := [.attack],
    cost := some { actionPoints := 1 }, power := some 3 } }

private def ally : CardDef := {
  id := ⟨"Truce fixture ally"⟩
  front := { name := "Test Ally", types := [.action], subtypes := [.ally], life := some 7 } }

private def spectra : CardDef := {
  id := ⟨"Truce fixture Spectra"⟩
  front := { name := "Test Spectra Aura", types := [.action], subtypes := [.aura], keywords := [.spectra] } }

private def act (p : PlayerId) (kind : ActionKind) : Action := ⟨.player p, kind⟩

private def withTruce (multiplayer : Bool) (selected : PlayerId := opponent) : Option (GameState × ObjId) := do
  let players := if multiplayer then [payer, opponent, third] else [payer, opponent]
  let config := if multiplayer then { format := .upf, mode := .upf 3 } else GameConfig.ccDuel
  let s : GameState := {
    config, cards := ⟨[truce, hero, attack, ally, spectra]⟩,
    turn := 5, active := some payer, phase := .actionPhase, turnOrder := players, pending := [.priority payer 0] }
  let placed ← players.foldlM (fun current p =>
    (placeCard ((current.setLife p 30).setPool p { resources := 2, actionPoints := 1 }) p .hero hero).map Prod.fst) s
  let (placed, card) ← placeInHand placed payer truce
  let (placed, _) ← placeCard placed payer .deck attack
  let passes := players.map (act · .pass)
  let entered ← runActions placed (act payer (.playCard card) :: passes)
  let [trigger] := entered.pendingTriggers | none
  let resolving ← runActions entered ([act payer (.pickTriggerStart payer), act payer (.pickTrigger trigger.id)] ++ passes)
  let done ← if multiplayer then runActions resolving [act payer (.pickMode (if selected == opponent then 0 else 1))]
    else some resolving
  let [id] := done.zone (.player payer .permanent) | none
  return (done, id)

private def endPhase : Option Bool := do
  let (s, aura) ← withTruce true third
  let (wrong, _) ← microStep { s with active := some opponent, pending := [.endPhaseStart opponent] }
  let (selected, _) ← (advance 64 { s with active := some third, pending := [.endPhaseStart third] } []).toOption
  let [trigger] := selected.pendingTriggers | none
  let settled ← runActions selected [act third (.pickTriggerStart payer), act payer (.pickTrigger trigger.id)]
  return truce.wfBool && wrong.pendingTriggers.isEmpty && trigger.source == aura &&
    settled.locate aura == none && settled.lifeOf payer == 33 && settled.lifeOf third == 33 &&
    settled.lifeOf opponent == 30

private def afterAttack (targetKind : Nat) : Option Bool := do
  let (s, aura) ← withTruce false
  let (s, incoming) ← placeInHand s opponent attack
  let (s, extra) ← if targetKind == 0 then some (s, none) else do
    let (changed, id) ← placeCard s payer .permanent (if targetKind == 1 then ally else spectra)
    some (changed, some id)
  let ready := { s with active := some opponent, pending := [.priority opponent 0] }
  let select := extra.toList.map fun id =>
    act opponent ((if targetKind == 1 then AttackTarget.ally id else .spectra id).selection)
  let waiting ← runActions ready (act opponent (.playCard incoming) :: select)
  if targetKind != 2 then
    let [trigger] := waiting.pendingTriggers | none
    let resolved ← resolveSingleTrigger waiting
    return trigger.source == aura && waiting.combat.isNone && resolved.locate aura == none &&
      (resolved.zone (.player payer .hand)).length == 1
  else
    return waiting.combat.isNone && waiting.pendingTriggers.length == 2 &&
      waiting.pendingTriggers.any (·.source == aura) &&
      extra.any (fun id => waiting.pendingTriggers.any (·.source == id))

#guard endPhase == some true
#guard afterAttack 0 == some true
#guard afterAttack 1 == some true
#guard afterAttack 2 == some true

end FabTest.Truce
