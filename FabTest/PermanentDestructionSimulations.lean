module

import FabCards.IAR
import FabCards.OMN
import FabCards.PEN
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabCards.OMN
meta import FabCards.PEN
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.PermanentDestructionSimulations

open Fab FabTest.CruSimulationFixtures

private def flow := FabCards.OMN.OMN_203
private def ponder := FabCards.DYN.DYN_244
private def attack := FabCards.WTR.WTR_203_R
private def ally := FabCards.IAR.Meta.IAR_221_meta

private def board (source : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel,
      cards := ⟨[source, flow, ponder, ally, attack, FabCards.ARC.runechantToken]⟩,
      active := some payer, turn := 4, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 23).setLife opponent 28).setPool payer { resources := 7, actionPoints := 1 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def resolveTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def selectedId? : Effect → Option ObjId
  | .finishDestroyPermanentChoice _ _ id _ _ _ => some id
  | _ => none

private def choosePermanent (s : GameState) (id : ObjId) : Option (GameState × List Event) := do
  let .chooseModal _ _ _ _ modes _ :: _ := s.pending | none
  let idx ← modes.findIdx? (fun effect => selectedId? effect == some id)
  (step 64 s ⟨.player payer, .pickMode idx⟩).toOption

private def arcRamp (card : CardDef) : Option Bool := do
  let (s, own) ← placeCard (board card) payer .permanent flow
  let (s, foreign) ← placeCard s opponent .permanent flow
  let (s, other) ← placeCard s payer .permanent ponder
  let (s, layer) ← placeInHand s payer card
  let choosing ← runActions s (play layer :: passBoth)
  let .chooseModal _ _ _ _ modes _ :: _ := choosing.pending | none
  let (accepted, events) ← choosePermanent choosing own
  let declined ← runActions choosing [⟨.player payer, .pickMode 0⟩]
  return modes.filterMap selectedId? == [own] &&
    events.contains (.destroyed own) && (accepted.locate own).isNone &&
    accepted.locate foreign == some (.player opponent .permanent) &&
    accepted.locate other == some (.player payer .permanent) &&
    (accepted.poolOf payer).actionPoints == 1 && (declined.poolOf payer).actionPoints == 0 &&
    declined.locate own == some (.player payer .permanent)

#guard [FabCards.OMN.OMN_100_R, FabCards.OMN.OMN_101_Y, FabCards.OMN.OMN_102_B].all
  fun card => arcRamp card == some true

private def attackWithFlow (card : CardDef) (powerReward : Bool) : Option Bool := do
  let (s, own) ← placeCard (board card) payer .permanent flow
  let (s, layer) ← placeInHand s payer card
  let attacking ← runActions s (play layer :: passBoth)
  let choosing ← resolveTrigger attacking
  let (accepted, _) ← choosePermanent choosing own
  let declined ← runActions choosing [⟨.player payer, .pickMode 0⟩]
  let first ← accepted.combat.bind CombatChain.activeLink?
  let second ← declined.combat.bind CombatChain.activeLink?
  return linkAttackPower accepted first == linkAttackPower declined second + (if powerReward then 2 else 0) &&
    linkHasKeyword accepted first .goAgain == !powerReward &&
    !linkHasKeyword declined second .goAgain && (accepted.locate own).isNone &&
    declined.locate own == some (.player payer .permanent)

#guard [FabCards.OMN.OMN_160_R, FabCards.OMN.OMN_161_Y, FabCards.OMN.OMN_162_B].all
  fun card => attackWithFlow card true == some true

#guard [FabCards.OMN.OMN_175_R, FabCards.OMN.OMN_176_Y, FabCards.OMN.OMN_177_B].all
  fun card => attackWithFlow card false == some true

private def sacrifice (card : CardDef) (discard : Bool) : Option Bool := do
  let (s, permanent) ← placeCard (board card) payer .permanent ally
  let (s, inHand) ← placeInHand s payer ally
  let (s, id) ← placeInHand s payer card
  let defending ← runActions s (play id :: (passBoth ++ passBoth))
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let asking ← resolveTrigger hit
  let choosing ← runActions asking [⟨.player payer, .pickMay true⟩]
  let method : Action := ⟨.player payer, .pickMode (if discard then 1 else 0)⟩
  let paid ← runActions choosing (method :: if discard then [⟨.player payer, .pickDiscardCard inHand⟩] else [])
  let declined ← runActions asking [⟨.player payer, .pickMay false⟩]
  return paid.lifeOf opponent == hit.lifeOf opponent - 2 &&
    declined.lifeOf opponent == hit.lifeOf opponent &&
    (paid.locate permanent).isSome == discard && (paid.locate inHand).isSome == !discard

#guard [FabCards.IAR.IAR_103_R, FabCards.IAR.IAR_104_Y, FabCards.IAR.IAR_105_B].all
  fun card => sacrifice card true == some true && sacrifice card false == some true

end FabTest.PermanentDestructionSimulations
