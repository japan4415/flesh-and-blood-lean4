module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.AshTokenTransformationSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def board (card : CardDef) : GameState :=
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[card, UPR.UPR_043, UPR.UPR_042]⟩, active := some payer,
    turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((initial.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 2, resources := 10 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def select : Action := ⟨.player payer, .pickMode 1⟩
private def decline : Action := ⟨.player payer, .pickMode 0⟩

private def transformedDragons (s : GameState) : List ObjId :=
  (s.zone (.player payer .permanent)).filter fun id =>
    (s.cardDefOf? id).any (·.id == UPR.UPR_042.id)

private def allAttached (s : GameState) : Bool :=
  (transformedDragons s).all fun id =>
    (s.obj? id).any (fun obj => obj.tokenMaterials == [UPR.UPR_043.id] && obj.life == UPR.UPR_042.front.life) &&
    (s.characteristics id).any (fun chars => chars.keywords.contains .phantasm && chars.keywords.contains (.arcaneBarrier 1))

private def rake (card : CardDef) (count : Nat) : Option Bool := do
  let available := createTokens (board card) payer UPR.UPR_043.id 3
  let available := createTokens available opponent UPR.UPR_043.id 1
  let (ready, source) ← placeInHand available payer card
  let options ← runActions ready (play source :: passBoth)
  let declined ← runActions options [decline]
  let transformed ← runActions options (List.replicate count select)
  return (transformedDragons transformed).length == count && allAttached transformed &&
    controlledPermanentCount transformed payer UPR.UPR_043.id == 4 - count &&
    controlledPermanentCount transformed opponent UPR.UPR_043.id == 1 &&
    controlledPermanentCount declined payer UPR.UPR_043.id == 4

#guard rake UPR.UPR_033_R 3 == some true
#guard rake UPR.UPR_034_Y 2 == some true
#guard rake UPR.UPR_035_B 1 == some true

private def single (card : CardDef) (onHit : Bool) : Option Bool := do
  let ready := if onHit then board card else createTokens (board card) payer UPR.UPR_043.id 1
  let (ready, source) ← placeInHand ready payer card
  let enter ← runActions ready (play source :: passBoth)
  let waiting ← if onHit then
    runActions enter (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
    else some enter
  let [trigger] ← some waiting.pendingTriggers | none
  let selecting ← runActions waiting ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let [prior] := selecting.zone (.player payer .permanent) | none
  let (transformed, events) ← (step 64 selecting select).toOption
  let [drag] := transformedDragons transformed | none
  return allAttached transformed && events.contains (.transformedToken prior drag) &&
    !events.contains (.destroyed prior) && (transformed.locate prior).isNone &&
    controlledPermanentCount transformed payer UPR.UPR_043.id == 0

#guard [UPR.UPR_018_R, UPR.UPR_019_Y, UPR.UPR_020_B].all fun card => single card false == some true
#guard [UPR.UPR_024_R, UPR.UPR_025_Y, UPR.UPR_026_B].all fun card => single card true == some true

end FabTest.AshTokenTransformationSimulations
