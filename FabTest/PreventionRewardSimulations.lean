module

import FabCards.HNT
import FabCards.MPW
import FabCards.OMN
import FabCards.OUT
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.MPW
meta import FabCards.OMN
meta import FabCards.OUT
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.PreventionRewardSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def attack := WTR.WTR_203_R
private def flow := OMN.OMN_203
private def ponder := DYN.DYN_244

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨attack :: cards⟩, active := some payer, turn := 5
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 12 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def provision (s : GameState) (card : CardDef) (origin : ZoneKind := .hand) : Option GameState := do
  let (s, id) ← placeCard s payer origin card
  let action := if card.front.playEffect.isSome then ActionKind.playCard id else .activateAbility id 0
  runActions s (act action :: passBoth)

private def hasReward (s : GameState) (token : CardDef) (amount : Nat) : Bool :=
  controlledPermanentCount s payer token.id == amount

private def pooled (card token : CardDef) (capacity : Nat) (origin : ZoneKind := .hand) :
    Option Bool := do
  let ready ← provision (board [card, token]) card origin
  let (punted, forbiddenEvents) := applyDamageWithPrevention ready payer .generic 1 (preventable := false)
  let (first, events) := applyDamageWithPrevention punted payer .arcane 1
  let (next, laterEvents) := applyDamageWithPrevention first payer .generic (max 1 (capacity - 1))
  let last := (applyDamageWithPrevention next payer .generic 1).1
  return hasReward ready token 0 && hasReward punted token 0 && punted.lifeOf payer == 29 &&
    !forbiddenEvents.contains (.tokenCreated payer payer token.id) &&
    hasReward first token 1 && first.lifeOf payer == 29 &&
    events.contains (.tokenCreated payer payer token.id) &&
    !laterEvents.contains (.tokenCreated payer payer token.id) && hasReward last token 1 &&
    last.lifeOf payer == (if capacity == 1 then 27 else 28)

#guard pooled ROS.ROS_120_R ARC.ARC_112 2 == some true
#guard pooled ROS.ROS_169_B ponder 2 == some true
#guard [(OMN.OMN_184_R, 3), (OMN.OMN_185_Y, 2), (OMN.OMN_186_B, 1)].all fun (card, value) =>
  pooled card flow value == some true
#guard [OMN.OMN_169_R, OMN.OMN_170_Y, OMN.OMN_171_B].all fun card => pooled card flow 1 == some true
#guard pooled OMN.OMN_142 ponder 1 .head == some true
#guard pooled OMN.OMN_143 flow 1 .chest == some true
#guard pooled OMN.OMN_144 ELE.ELE_110 1 .legs == some true

private def fixed (card token : CardDef) : Option Bool := do
  let ready ← provision (board [card, token]) card
  let failed := (applyDamageWithPrevention ready payer .arcane 1 (preventable := false)).1
  let afterFailed := (applyDamageWithPrevention failed payer .physical 1).1
  let first := (applyDamageWithPrevention ready payer .physical 1).1
  let next := (applyDamageWithPrevention first payer .generic 1).1
  return hasReward failed token 0 && hasReward afterFailed token 0 &&
    hasReward first token 1 && hasReward next token 1 &&
    failed.lifeOf payer == 29 && afterFailed.lifeOf payer == 28 &&
    first.lifeOf payer == 30 && next.lifeOf payer == 29

#guard [ (HVY.HVY_140_R, TCC.TCC_105), (HVY.HVY_160_R, HVY.HVY_240), (HVY.HVY_180_R, TCC.TCC_107),
  (MPW.MPW_073_R, MPW.MPW_134), (MPW.MPW_074_R, MPW.MPW_135) ].all
    fun (card, token) => fixed card token == some true

private def brushOff (card : CardDef) (limit next : Nat) : Option Bool := do
  let ready ← provision (board [card]) card
  let large := (applyDamageWithPrevention ready payer .generic (limit + 1)).1
  let small := (applyDamageWithPrevention large payer .arcane next).1
  let follow := (applyDamageWithPrevention small payer .physical 1).1
  let unpreventable := (applyDamageWithPrevention ready payer .generic next (preventable := false)).1
  let unshielded := (applyDamageWithPrevention unpreventable payer .physical 1).1
  return large.lifeOf payer == 30 - Int.ofNat (limit + 1) && small.lifeOf payer == large.lifeOf payer &&
    follow.lifeOf payer == small.lifeOf payer - 1 && unshielded.lifeOf payer == 29 - Int.ofNat next

#guard [(OUT.OUT_228_R, 3), (OUT.OUT_229_Y, 2), (OUT.OUT_230_B, 1)].all fun (card, limit) =>
  (List.range limit).all fun n => brushOff card limit (n + 1) == some true

private def peace (card : CardDef) (amount : Nat) : Option Bool := do
  let ready ← provision (board [card, ponder]) card
  let arcane := (applyDamageWithPrevention ready payer .arcane 1).1
  let attack := (applyDamageWithPrevention arcane payer .physical (amount + 1)).1
  let later := (applyDamageWithPrevention attack payer .physical 1).1
  return hasReward ready ponder 1 && arcane.lifeOf payer == 29 && attack.lifeOf payer == 28 &&
    later.lifeOf payer == 27

#guard [(OUT.OUT_231_R, 4), (OUT.OUT_232_Y, 3), (OUT.OUT_233_B, 2)].all fun (card, amount) =>
  peace card amount == some true

private def misfire (boosted : Bool) : Option Bool := do
  let card := HNT.HNT_250
  let s := board [card]
  let ready ← provision { s with boostsThisTurn := if boosted then [payer] else [] } card .arms
  let physical := (applyDamageWithPrevention ready payer .physical 1).1
  let arcane := (applyDamageWithPrevention physical payer .arcane 3).1
  return physical.lifeOf payer == 29 && arcane.lifeOf payer == (if boosted then 28 else 27)

#guard [false, true].all fun boosted => misfire boosted == some true

private def cove : Option Bool := do
  let card := HVY.HVY_197
  let ready ← provision (board [card]) card .head
  let first := (applyDamageWithPrevention ready payer .generic 1).1
  let next := (applyDamageWithPrevention first payer .arcane 1).1
  return (ready.poolOf payer).resources == 9 && first.lifeOf payer == 30 && next.lifeOf payer == 29

#guard cove == some true

private def combatReward : Option Bool := do
  let card := ROS.ROS_120_R
  let token := ARC.ARC_112
  let ready ← provision (board [card, token]) card
  let enemy := { (ready.setPool opponent { actionPoints := 1, resources := 8 }) with
    active := some opponent, pending := [.priority opponent 0] }
  let (enemy, source) ← placeInHand enemy opponent attack
  let passes := passBoth.reverse
  let defending ← runActions enemy (defend (.playCard source) :: passes ++ passes)
  let damage ← runActions defending (act .defendDone :: passes ++ [defend .pass])
  let (done, events) ← (step 64 damage (act .pass)).toOption
  return hasReward done token 1 && done.objectsCreatedThisTurn.contains (payer, token.id) &&
    done.auraActivityThisTurn.contains payer && events.contains (.tokenCreated payer payer token.id)

#guard combatReward == some true

end FabTest.PreventionRewardSimulations
