module

import FabCards.DYN
import FabCards.HVY
import FabCards.MPW
import FabCards.OMN
import FabCards.SEA
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabCards.HVY
meta import FabCards.MPW
meta import FabCards.OMN
meta import FabCards.SEA
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.GoldCounts

open Fab FabCards FabTest.CruSimulationFixtures

private def gold := DYN.DYN_243
private def aegis := HVY.HVY_051
private def skull := OMN.OMN_240_Y

private def attacker : CardDef :=
  { id := ⟨"fixture-gold-reaction-attacker"⟩
    front := { name := "Fixture attacker", types := [.action], subtypes := [.attack]
               cost := some { actionPoints := 1 }, power := some 3 } }

private def initial (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [gold, aegis, skull, attacker]⟩, active := some payer
    turnOrder := [payer, opponent], turn := 6, phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 6 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def counts (card : CardDef) (zone : ZoneKind) : Option Bool := do
  let s := createTokens (initial [card]) payer gold.id 1
  let (s, equipped) ← placeCard s payer zone card
  let erased : ContinuousEffect := {
    id := s.nextTimestamp, controller := opponent, source := equipped, target := .obj equipped
    op := .loseAllAbilities, timestamp := ⟨s.nextTimestamp⟩, duration := .thisTurn }
  let suppressed := { s with activeEffects := [erased] }
  let goldToken : CardFilter := { types := [.token], nameIn := ["Gold"] }
  return card.front.wfBool && s.controlledGoldCount payer == 2 && suppressed.controlledGoldCount payer == 1 &&
    (permanentDestructionChoices s payer .gold).contains equipped &&
    !(permanentDestructionChoices s payer goldToken).contains equipped &&
    !(permanentDestructionChoices suppressed payer .gold).contains equipped &&
    ((s.characteristics equipped).any (·.name == card.front.name)) &&
    (printedAndGrantedActivations s equipped).all (fun ability =>
      match ability with | .activated .. => false | _ => true)

#guard [(aegis, .weapon), (skull, .permanent), (SUP.SUP_247, .head), (SUP.SUP_248, .chest),
  (SUP.SUP_249, .arms), (SUP.SUP_250, .legs)].all fun (card, zone) => counts card zone == some true

private def hunt (card : CardDef) (hasExtraGold : Bool) : Option Bool := do
  let base := initial [card]
  let s ← if hasExtraGold then (placeCard base opponent .weapon aegis).map Prod.fst else some base
  let (s, held) ← placeInHand s payer card
  let attacking ← runActions s (act (.playCard held) :: passBoth)
  let resolved ← if card.id == SEA.SEA_162_Y.id then resolveSingleTrigger attacking else some attacking
  let link ← resolved.combat.bind CombatChain.activeLink?
  let power := card.front.power.getD 0 + (if card.id == SEA.SEA_163_Y.id && hasExtraGold then 2 else 0)
  let discount := if card.id == SEA.SEA_165_Y.id && hasExtraGold then 2 else 0
  return card.front.wfBool && s.lessGoldThanOpponent payer == hasExtraGold &&
    linkAttackPower resolved link == power.toNat &&
    linkHasKeyword resolved link .goAgain == (card.id == SEA.SEA_162_Y.id && hasExtraGold) &&
    linkHasKeyword resolved link .overpower == (card.id == SEA.SEA_164_Y.id && hasExtraGold) &&
    (resolved.poolOf payer).resources == 10 - ((card.front.cost.map (·.resources)).getD 0 - discount)

#guard [SEA.SEA_162_Y, SEA.SEA_163_Y, SEA.SEA_164_Y, SEA.SEA_165_Y].all fun card =>
  hunt card false == some true && hunt card true == some true

private def spendGold (card : CardDef) : Option Bool := do
  let (s, gear) ← placeCard (initial [card]) opponent .weapon aegis
  let (s, held) ← placeInHand s opponent card
  let (s, attack) ← placeInHand s payer attacker
  let opened ← runActions s (act (.playCard attack) :: passBoth ++ passBoth)
  let reaction ← runActions opened (other .defendDone :: passBoth ++ [act .pass])
  let paid ← runActions reaction [other (.playCard held), other (.pickMay true), other (.pickObjectTarget gear)]
  let settled ← runActions paid passBoth.reverse
  let link ← settled.combat.bind CombatChain.activeLink?
  return card.front.wfBool &&
    (paid.zone (.player opponent .graveyard)).any (fun id => (paid.cardDefOf? id).any (·.id == aegis.id)) &&
    (paid.poolOf opponent).resources == 0 &&
    link.defending.any (fun id => (settled.cardDefOf? id).any (·.id == card.id))

#guard [MPW.MPW_053_R, MPW.MPW_054_Y, MPW.MPW_055_B].all fun card => spendGold card == some true

end FabTest.GoldCounts
