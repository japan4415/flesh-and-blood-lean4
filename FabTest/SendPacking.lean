module

import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.SendPacking

open Fab FabCards.HVY FabTest.CruSimulationFixtures

private def defender : CardDef :=
  { id := ⟨"Send Packing fixture defender"⟩
    front := { name := "Guard", types := [.block], defense := some 6 } }

private def bait : CardDef :=
  { id := ⟨"Send Packing fixture arsenal"⟩
    front := { name := "Reserve", types := [.action] } }

private def board : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[HVY_012_Y, defender, bait]⟩, active := some payer
      turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((initial.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 3 }

private def attacker (act : ActionKind) : Action := ⟨.player payer, act⟩
private def defendingPlayer (act : ActionKind) : Action := ⟨.player opponent, act⟩

private def attackAndBanish : Option (GameState × ObjId × ObjId) := do
  let (s, attack) ← placeInHand board payer HVY_012_Y
  let (s, block) ← placeInHand s opponent defender
  let (s, arsenal) ← placeCard s opponent .arsenal bait
  let s := updateSingleObject s arsenal fun obj => { obj with faceDown := true }
  let triggered ← runActions s (attacker (.playCard attack) :: passBoth)
  let banished ← resolveSingleTrigger triggered
  let [card] ← some (banished.zone (.player opponent .banished)) | none
  return (banished, block, card)

private def resolveLink (hit conceal : Bool) : Option Bool := do
  let (banished, block, card) ← attackAndBanish
  let checked := if conceal then
      updateSingleObject banished card fun obj => { obj with concealments := obj.concealments + 1 }
    else banished
  let began ← runActions checked passBoth
  let blocked ← runActions began (if hit then [] else [defendingPlayer (.defendCard block)])
  let damage ← runActions blocked ([defendingPlayer .defendDone] ++ passBoth ++ passBoth ++ passBoth)
  let resolved ← resolveSingleTrigger damage
  let returned := !(hit || conceal)
  return (banished.zone (.player opponent .arsenal)).isEmpty &&
    (banished.obj? card).any (!·.faceDown) && banished.delayedTriggers.length == 1 &&
    resolved.lifeOf opponent == (if hit then 14 else 20) &&
    (resolved.zone (.player opponent .banished)).contains card == !returned &&
    (resolved.zone (.player opponent .hand)).any (fun id => (resolved.cardDefOf? id).any (·.id == bait.id)) == returned

private def closesBeforeResolution : Option Bool := do
  let (banished, _, card) ← attackAndBanish
  let closed := (finishCombatClose banished []).1
  return closed.delayedTriggers.isEmpty && (closed.zone (.player opponent .banished)).contains card

#guard HVY_012_Y.wfBool
#guard resolveLink false false == some true
#guard resolveLink false true == some true
#guard resolveLink true false == some true
#guard closesBeforeResolution == some true

end FabTest.SendPacking
