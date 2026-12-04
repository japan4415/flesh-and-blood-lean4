module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.BloodDrippingFrenzy

open Fab FabCards FabTest.CruSimulationFixtures

private def frenzy := DTD.DTD_111_B
private def offering := DTD.DTD_107_B

private def fixture (power : Int) : CardDef := {
  id := ⟨"Frenzy fixture " ++ toString power⟩
  front := { name := "Fixture", types := [.action], subtypes := [.attack], power := some power, pitch := some 2 } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[frenzy, offering, fixture 2, fixture 5, fixture 6]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (offeringFirst : Bool) : Option Bool := do
  let (s, held) ← placeInHand board payer frenzy
  let (s, offered) ← placeInHand s payer offering
  let (s, six) ← placeInHand s payer (fixture 6)
  let (s, five) ← placeInHand s payer (fixture 5)
  let (s, pitch) ← placeInHand s payer (fixture 2)
  let (s, deck) ← placeCard s payer .deck (fixture 2)
  let paying ← runActions s [act (.playCard held), act (.pitchCard pitch)]
  let options := legalActions paying
  let order := if offeringFirst then [offered, six, five] else [six, offered, five]
  let choose (id : ObjId) := act (.pickShuffleCard (some id))
  let resolved ← runActions paying (order.map choose ++ [act (.pickShuffleCard none)] ++ passBoth)
  let hand := resolved.zone (.player payer .hand)
  let banished := resolved.zone (.player payer .banished)
  let expected := if offeringFirst then 1 else 2
  return frenzy.wfBool && !(options.contains (act (.pickShuffleCard none))) &&
    !(options.contains (choose pitch)) && order.all (options.contains ∘ choose) &&
    banished.length == 3 && (resolved.locate deck).isNone && hand.length == 1 &&
    hand.any (fun id => (resolved.cardDefOf? id).any (·.id == (fixture 2).id)) &&
    resolved.activeEffects.any (fun effect =>
      effect.target == .allAttacks { anySupertypes := [.class_ .brute, .talent .shadow] } &&
      effect.op == .addPower expected) && (resolved.poolOf payer).actionPoints == 1

#guard scenario true == some true
#guard scenario false == some true

end FabTest.BloodDrippingFrenzy
