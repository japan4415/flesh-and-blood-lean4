module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.ArcLightning

open Fab FabCards FabTest.CruSimulationFixtures

private def lightning := ROS.ROS_010_Y

private def hero : CardDef := {
  id := ⟨"Arc Lightning fixture hero"⟩
  front := { name := "Aurora", types := [.hero], life := some 30 } }

private def ally : CardDef := {
  id := ⟨"Arc Lightning fixture ally"⟩
  front := { name := "Test Ally", types := [.action], subtypes := [.ally], life := some 6 } }

private def attack : CardDef := {
  id := ⟨"Arc Lightning fixture attack"⟩
  front := {
    name := "Test Attack", types := [.action], subtypes := [.attack], power := some 3,
    cost := some { actionPoints := 1 } } }

private def tool : CardDef := {
  id := ⟨"Arc Lightning fixture weapon"⟩
  front := {
    name := "Test Weapon", types := [.weapon], subtypes := [.staff],
    abilities := [
      .activated .action false {} [] none true { body := .nop },
      .activated .instant false {} [] none true { body := .nop },
      .activated .instant false {} [] none false { body := .prim (.gainAP .controller (.const 1)) }
    ] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def arc (s : GameState) (target : ObjId) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([act (.pickTriggerStart payer), act (.pickTrigger trigger.id none (some target))] ++ passBoth)

private def onTurn : Option Bool := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[lightning, hero, ally, attack, tool]⟩,
    turn := 5, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let start := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, _) ← placeCard start payer .hero hero
  let (s, target) ← placeCard s opponent .hero hero
  let (s, living) ← placeCard s opponent .permanent ally
  let (s, wand) ← placeCard s payer .weapon tool
  let (s, card) ← placeInHand s payer lightning
  let (s, attackCard) ← placeInHand s payer attack
  let cast ← runActions s (act (.playCard card) :: passBoth)
  let [source] := cast.pendingTriggers.map (·.source) | none
  let own ← arc cast target
  let activated ← runActions own (act (.activateAbility wand 0) :: passBoth)
  let afterActivation ← arc activated living
  let rawAP ← runActions afterActivation (act (.activateAbility wand 2) :: passBoth)
  let attacking ← runActions rawAP ([act (.playCard attackCard), act (.pickHeroTarget opponent)] ++ passBoth ++ passBoth)
  let attacked ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth ++ passBoth)
  let result ← arc attacked target
  let ready := { result with active := some opponent, pending := [.priority payer 0] }
  let offTurn ← runActions ready (act (.activateAbility wand 1) :: passBoth)
  return lightning.wfBool && (cast.poolOf payer).actionPoints == 1 && own.lifeOf opponent == 29 &&
    (livingPermanent? afterActivation living).map Prod.snd == some 5 && rawAP.pendingTriggers.isEmpty &&
    (rawAP.poolOf payer).actionPoints == 2 && (attacked.poolOf payer).actionPoints == 2 &&
    attacked.lifeOf opponent == 26 && result.lifeOf opponent == 25 &&
    result.arcaneDamageThisTurn.length == 3 &&
    result.arcaneDamageThisTurn.all (fun hit => hit.source == source && hit.amount == 1) &&
    offTurn.pendingTriggers.isEmpty && (offTurn.poolOf payer).actionPoints == 2

#guard onTurn == some true

end FabTest.ArcLightning
