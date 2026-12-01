module

import FabCards.DTD
import FabCards.HVY
import FabCards.PEN
import FabCards.ROS
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.HVY
meta import FabCards.PEN
meta import FabCards.ROS
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.SimultaneousDefenseSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef :=
  { id := ⟨"Together fixture attack"⟩
    front := {
      name := "Together fixture attack", types := [.action], subtypes := [.attack],
      cost := some { actionPoints := 1 }, power := some 7, defense := some 2 } }

private def companion (power : Int) (color : ColorStrip := .yellow) : CardDef :=
  { id := ⟨"Together fixture " ++ toString power ++ " " ++ reprStr color⟩
    front := { attack.front with power := some power, color := some color } }

private def nonAttack : CardDef :=
  { id := ⟨"Together fixture non-attack"⟩, front := { attack.front with subtypes := [] } }

private def reply := WTR.WTR_215_R

private def board (cards : List CardDef) : GameState :=
  let game : GameState := {
    config := .ccDuel, cards := ⟨[attack, reply, nonAttack, TCC.TCC_105, TCC.TCC_107, DYN.DYN_243] ++ cards⟩,
    turn := 8, active := some payer, turnOrder := [payer, opponent], phase := .actionPhase,
    pending := [.priority payer 0] }
  (((game.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 2, resources := 8 })
    |>.setPool opponent { resources := 6 }

private def defense (s : GameState) (card : CardDef) (zone : ZoneKind)
    (others : List CardDef) : Option GameState := do
  let (s, attacker) ← placeInHand s payer attack
  let (s, first) ← placeCard s opponent zone card
  let placed ← others.foldlM (fun (state, seen) other => do
    let (next, id) ← placeInHand state opponent other
    return (next, id :: seen)) (s, [])
  let waiting ← runActions placed.1 (⟨.player payer, .playCard attacker⟩ :: (passBoth ++ passBoth))
  let blocks := (first :: placed.2).map fun id => Action.mk (.player opponent) (.defendCard id)
  runActions waiting (blocks ++ [⟨.player opponent, .defendDone⟩])

private def resolveBlockTrigger (s : GameState) : Option GameState := do
  let [trig] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart opponent⟩,
    ⟨.player opponent, .pickTrigger trig.id⟩] ++ passBoth)

private def countArmor (card : CardDef) (zone : ZoneKind) (companions : List CardDef) : Option Bool := do
  let declared ← defense (board (card :: companions)) card zone companions
  let settled ← if companions.isEmpty then some declared else resolveBlockTrigger declared
  let link ← settled.combat.bind CombatChain.activeLink?
  return linkTotalDefense settled link == clampNonNeg (card.front.defense.getD 0) +
    (if companions.isEmpty then 0 else 3)

#guard [(DTD.DTD_206, .weapon), (PEN.PEN_044, .head), (PEN.PEN_045, .chest),
    (PEN.PEN_046, .arms), (PEN.PEN_047, .legs)].all fun (card, zone) =>
  countArmor card zone [] == some true && countArmor card zone [companion 5] == some true

private def laterReaction : Option Bool := do
  let card := PEN.PEN_044
  let (s, id) ← placeInHand (board [card]) opponent reply
  let defended ← defense s card .head []
  let played ← runActions defended (passBoth ++ [⟨.player payer, .pass⟩, ⟨.player opponent, .playCard id⟩])
  let resolved ← runActions played passBoth.reverse
  let link ← resolved.combat.bind CombatChain.activeLink?
  return link.defending.length == 2 && resolved.pendingTriggers.isEmpty

#guard laterReaction == some true

private def tokenReward (card token : CardDef) (zone : ZoneKind) (cards : List CardDef)
    (expected : Bool) : Option Bool := do
  let defended ← defense (board (card :: cards)) card zone cards
  let settled ← if expected then resolveBlockTrigger defended else some defended
  return defended.pendingTriggers.isEmpty == !expected &&
    controlledPermanentCount settled opponent token.id == (if expected then 1 else 0)

#guard tokenReward HVY.HVY_008 TCC.TCC_105 .head [companion 6] true == some true
#guard tokenReward HVY.HVY_008 TCC.TCC_105 .head [companion 5] false == some true
#guard tokenReward SUP.SUP_131_B TCC.TCC_107 .hand [companion 6] true == some true
#guard tokenReward SUP.SUP_131_B TCC.TCC_107 .hand [companion 5] false == some true
#guard tokenReward HVY.HVY_054 DYN.DYN_243 .head [companion 6, companion 5] true == some true
#guard tokenReward HVY.HVY_054 DYN.DYN_243 .head [companion 6, companion 5 .red] false == some true

private def follows (card : CardDef) (withOther : Bool) : Option Bool := do
  let another := companion 5
  let (s, top) ← placeCard (board [card, another]) opponent .deck attack
  let defended ← defense s card .hand (if withOther then [another] else [])
  let checked ← if withOther then resolveBlockTrigger defended else some defended
  let link ← checked.combat.bind CombatChain.activeLink?
  let peeking := match checked.pending.head? with
    | some (.chooseOpt player id _ _) => player == opponent && id == top
    | _ => false
  return peeking == withOther &&
    linkTotalDefense checked link == clampNonNeg (card.front.defense.getD 0) + (if withOther then 3 else 0)

#guard [SUP.SUP_233_R, SUP.SUP_234_Y, SUP.SUP_235_B].all fun card =>
  follows card true == some true && follows card false == some true

private def face (paired : Bool) : Option Bool := do
  let card := ROS.ROS_114
  let other := companion 6
  let (s, spare) ← placeInHand (board [card, other]) payer attack
  let (s, top) ← placeCard s opponent .deck attack
  let defended ← defense s card .head (if paired then [other, nonAttack] else [other])
  let settled ← if paired then resolveBlockTrigger defended else some defended
  return (settled.locate spare).isNone == paired && (settled.locate top).isNone == paired &&
    (settled.zone (.player opponent .hand)).length == (if paired then 1 else 0)

#guard face true == some true
#guard face false == some true

end FabTest.SimultaneousDefenseSimulations
