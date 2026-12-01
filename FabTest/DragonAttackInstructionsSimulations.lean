module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.DragonAttackInstructionsSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def dragon := UPR.UPR_042

private def ordinaryAlly : CardDef :=
  { dragon with id := ⟨"dragon-instructions-fixture-ally"⟩
                front := { dragon.front with subtypes := [.ally] } }

private def red : CardDef :=
  { id := ⟨"dragon-instructions-fixture-red"⟩, front := {
      name := "Fixture red action", types := [.action], color := some .red, pitch := some 1,
      keywords := [.goAgain], cost := some { actionPoints := 1 } } }

private def yellow : CardDef :=
  { id := ⟨"dragon-instructions-fixture-yellow"⟩, front := {
      name := "Fixture yellow action", types := [.action], color := some .yellow, pitch := some 2,
      keywords := [.goAgain], cost := some { actionPoints := 1 } } }

private def expensive : CardDef :=
  { id := ⟨"dragon-instructions-fixture-paid"⟩, front := {
      name := "Fixture paid action", types := [.action], cost := some { actionPoints := 1, resources := 1 } } }

private def board (hero : CardDef) (resources : Nat) : GameState :=
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[hero, dragon, ordinaryAlly, red, yellow, expensive,
      UPR.UPR_003, UPR.Meta.UPR_043_meta]⟩, active := some payer, turn := 3, phase := .actionPhase,
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((initial.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 2, resources }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩
private def canAttack (s : GameState) (id : ObjId) : Bool :=
  (availableActivations s payer).any (fun (source, _, _, _) => source == id)

private def pitchColor (hero card : CardDef) (expect : Bool) : Option Bool := do
  let (ready, heroId) ← placeCard (board hero 0) payer .hero hero
  let (ready, id) ← placeInHand ready payer expensive
  let (ready, pitch) ← placeInHand ready payer card
  let paid ← runActions ready [play id, ⟨.player payer, .pitchCard pitch⟩]
  let settled ← if expect then do
    let [trigger] ← some paid.pendingTriggers | none
    if trigger.source != heroId then none else
    runActions paid ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  else some paid
  return controlledPermanentCount settled payer UPR.Meta.UPR_043_meta.id == (if expect then 1 else 0) &&
    settled.pendingTriggers.isEmpty

#guard pitchColor UPR.UPR_001 red true == some true
#guard pitchColor UPR.UPR_002 red true == some true
#guard pitchColor UPR.UPR_002 yellow false == some true

private def storm (hero earlier : CardDef) (expect : Bool) : Option Bool := do
  let (ready, _) ← placeCard (board hero 0) payer .hero hero
  let (ready, member) ← placeCard ready payer .permanent dragon
  let (ready, ordinary) ← placeCard ready payer .permanent ordinaryAlly
  let (equipped, staff) ← placeCard ready payer .weapon UPR.UPR_003
  let (equipped, prior) ← placeInHand equipped payer earlier
  let prepared ← runActions equipped (play prior :: passBoth)
  let (_, index, _, _) ← (availableActivations prepared payer).find? (fun (source, _, _, _) => source == member)
  let action : Action := ⟨.player payer, .activateAbility member index⟩
  let attacked ← runActions prepared (action :: (passBoth ++ passBoth))
  let link ← attacked.combat.bind CombatChain.activeLink?
  let resolved ← runActions attacked (⟨.player opponent, .defendDone⟩ ::
    (passBoth ++ passBoth ++ passBoth ++ passBoth))
  let restored := resolved.setPool payer { actionPoints := 1, resources := 0 }
  let (lost, _) := destroyObject prepared staff
  return !canAttack ready member && !canAttack prepared ordinary && !canAttack lost member &&
    link.attackSource == some member && linkHasKeyword attacked link .goAgain == expect &&
    (resolved.poolOf payer).actionPoints == (if expect then 2 else 1) &&
    !canAttack restored member

#guard storm UPR.UPR_001 red true == some true
#guard storm UPR.UPR_002 yellow false == some true

end FabTest.DragonAttackInstructionsSimulations
