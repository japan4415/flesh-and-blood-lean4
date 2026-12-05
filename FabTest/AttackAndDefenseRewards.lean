module

import FabCards.DTD
import FabCards.HVY
import FabCards.MST
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.HVY
meta import FabCards.MST
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.AttackAndDefenseRewards

open Fab FabCards FabTest.CruSimulationFixtures

private def strike : CardDef :=
  { id := ⟨"fixture-reward-strike"⟩
    front := {
      name := "Fixture reward strike", types := [.action], subtypes := [.attack], power := some 5
      defense := some 3, keywords := [.goAgain], cost := some { actionPoints := 1 } } }

private def twins : CardDef :=
  { strike with id := ⟨"fixture-reward-twins"⟩, front := { strike.front with name := "Twin Twisters" } }

private def reaction : CardDef :=
  { id := ⟨"fixture-reward-reaction"⟩
    front := { name := "Fixture reward reaction", types := [.attackReaction], cost := some {} } }

private def shadow : CardDef :=
  { id := ⟨"fixture-reward-shadow"⟩
    front := {
      name := "Fixture reward Shadow hero", types := [.hero], supertypes := [.talent .shadow],
      life := some 40 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [strike, twins, reaction, shadow]⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let ready := ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 5, resources := 10 }
  ready.setPool opponent { actionPoints := 5, resources := 10 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def start (s : GameState) (card : CardDef) : Option GameState := do
  let (s, held) ← placeInHand s payer card
  runActions s (act (.playCard held) :: passBoth)

private def unblocked (s : GameState) : Option GameState :=
  runActions s (passBoth ++ [other .defendDone] ++ passBoth ++ passBoth)

private def spinning (card previous : CardDef) (enables : Bool) : Option Bool := do
  let first ← start (board [card, previous]) previous
  let hit ← unblocked first
  let continuing ← runActions hit passBoth
  let attacking ← start continuing card
  let link ← attacking.combat.bind CombatChain.activeLink?
  let dealt ← unblocked attacking
  let settled ← if enables then resolveSingleTrigger dealt else some dealt
  let deck := settled.zone (.player payer .deck)
  return card.front.wfBool && linkAttackPower attacking link == (card.front.power.getD 0).toNat + (if enables then 1 else 0) &&
    dealt.pendingTriggers.length == (if enables then 1 else 0) &&
    deck.any (fun id => (settled.cardDefOf? id).any (·.id == card.id)) == enables

#guard [OUT.OUT_062_R, OUT.OUT_063_Y, OUT.OUT_064_B].all fun card =>
  spinning card twins true == some true && spinning card card true == some true && spinning card strike false == some true

private def trouble (card : CardDef) (twice : Bool) : Option Bool := do
  let (s, _) ← placeCard (board [card]) opponent .deck strike
  let (s, _) ← placeCard s opponent .deck strike
  let (s, first) ← placeInHand s payer reaction
  let (s, second) ← placeInHand s payer reaction
  let attacking ← start s card
  let reacting ← runActions attacking (passBoth ++ [other .defendDone] ++ passBoth)
  let once ← runActions reacting (act (.playCard first) :: passBoth)
  let ready ← if twice then runActions once (act (.playCard second) :: passBoth) else some once
  let link ← ready.combat.bind CombatChain.activeLink?
  let dealt ← runActions ready passBoth
  let settled ← if twice then resolveSingleTrigger dealt else some dealt
  return card.front.wfBool && link.attackReactionCount == (if twice then 2 else 1) &&
    linkAttackPower ready link == (card.front.power.getD 0).toNat + (if twice then 2 else 0) &&
    (settled.zone (.player opponent .banished)).length == (if twice then 2 else 0)

#guard [MST.MST_112_R, MST.MST_113_Y, MST.MST_114_B].all fun card =>
  trouble card true == some true && trouble card false == some true

private def lay (card : CardDef) (targetsShadow : Bool) : Option Bool := do
  let s := board [card]
  let ready ← if targetsShadow then (placeCard s opponent .hero shadow).map Prod.fst else some s
  let (ready, one) ← placeCard ready opponent .banished strike
  let (ready, two) ← placeCard ready opponent .banished strike
  let entering ← start ready card
  let attacking ← if targetsShadow then resolveSingleTrigger entering else some entering
  let link ← attacking.combat.bind CombatChain.activeLink?
  let hit ← unblocked attacking
  let choosing ← resolveSingleTrigger hit
  let resolved ← runActions choosing [act (.pickMode 1)]
  return card.front.wfBool && linkAttackPower attacking link == (card.front.power.getD 0).toNat +
    (if targetsShadow then 1 else 0) && (resolved.obj? two).any (·.faceDown) &&
    (resolved.obj? one).any (!·.faceDown)

#guard [DTD.DTD_082_R, DTD.DTD_083_Y, DTD.DTD_084_B].all fun card =>
  lay card true == some true && lay card false == some true

private def stacked (card : CardDef) (bonus : Nat) : Option Bool := do
  let supported ← start (board [card]) card
  let [aura] := supported.zone (.player payer .permanent) | none
  let theirTurn := { supported with
    active := some opponent, turn := supported.turn + 1, pending := [.priority opponent 0] }
  let (s, defender) ← placeInHand theirTurn payer strike
  let (s, attack) ← placeInHand s opponent strike
  let defending ← runActions s (other (.playCard attack) :: passBoth.reverse ++ passBoth.reverse)
  let guarded ← runActions defending [act (.defendCard defender)]
  let link ← guarded.combat.bind CombatChain.activeLink?
  let ourTurn := { supported with turn := supported.turn + 2, pending := [.startPhaseWork payer, .actionPhaseStart payer] }
  let (ready, _) ← placeCard ourTurn payer .deck strike
  let (waiting, _) ← (advance 64 ready []).toOption
  let [trigger] := waiting.pendingTriggers | none
  let returning ← runActions waiting [act (.pickTriggerStart trigger.controller), act (.pickTrigger trigger.id)]
  let [drawn] := returning.zone (.player payer .hand) | none
  let settled ← runActions returning [act (.handToDeckPick drawn)]
  return card.front.wfBool && linkTotalDefense guarded link == 3 + bonus &&
    settled.locate aura == none && (settled.zone (.player payer .deck)).length == 1

#guard [(HVY.HVY_068_R, 3), (HVY.HVY_069_Y, 2), (HVY.HVY_070_B, 1)].all fun (card, bonus) =>
  stacked card bonus == some true

end FabTest.AttackAndDefenseRewards
