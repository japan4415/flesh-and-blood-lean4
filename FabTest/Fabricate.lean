module

import FabCards.EVO
import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.Fabricate

open Fab FabCards FabTest.CruSimulationFixtures

private def fabricate := EVO.EVO_146_R

private def evo : CardDef := {
  id := ⟨"Fabricate test Evo"⟩,
  front := {
    name := "Test Evo", types := [.action, .equipment], subtypes := [.evo, .head],
    defense := some 2 } }

private def drawn : CardDef := {
  id := ⟨"Fabricate draw"⟩, front := { name := "Test Draw", types := [.action] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def setup (mode : Nat) : Option (GameState × ObjId × ObjId × ObjId) := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[fabricate, evo, drawn, TCC.TCC_003, TCC.TCC_004]⟩,
    turn := 4, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := (s.setLife payer 30).setLife opponent 30
  let (s, own) ← placeCard s payer .head evo
  let (s, other) ← placeCard s opponent .head evo
  let (s, _) ← placeCard s payer .inventory TCC.TCC_003
  let (s, _) ← placeCard s payer .inventory TCC.TCC_004
  let (s, _) ← placeCard s payer .deck drawn
  let (s, payment) ← placeInHand s payer evo
  let (s, spell) ← placeInHand s payer fabricate
  let announced ← runActions s [act (.playCard spell)]
  let options := (legalActions announced).filter fun action =>
    match action.kind with
    | .pickMode _ => true
    | _ => false
  if options.length != 6 || !fabricate.wfBool then none else
    let finished ← runActions announced (act (.pickMode mode) :: passBoth)
    some (finished, own, other, payment)

private def equipAndBuff : Option Bool := do
  let (finished, own, other, _) ← setup 0
  let chest ← (finished.zone (.player payer .chest)).head?
  let remaining ← (finished.zone (.player payer .inventory)).head?
  return (finished.cardDefOf? chest).any (·.id == TCC.TCC_004.id) &&
    (finished.cardDefOf? remaining).any (·.id == TCC.TCC_003.id) &&
    finished.locate own == some (.player payer .head) &&
    (finished.characteristics own).any (·.defense == some 3) &&
    (finished.characteristics other).any (·.defense == some 2)

private def attachAndBanish (accept : Bool) : Option Bool := do
  let (choosing, own, _, payment) ← setup 5
  let subcard ← (choosing.zone (.player payer .subcards)).head?
  let choose := if accept then [act (.pickShuffleCard (some payment))] else []
  let finished ← runActions choosing (choose ++ [act (.pickShuffleCard none)])
  let inHand := finished.zone (.player payer .hand)
  let banished := finished.zone (.player payer .banished)
  return choosing.zone .stack == [] && (choosing.obj? subcard).any (·.subCardOf == some own) &&
    (finished.cardDefOf? subcard).any (·.id == fabricate.id) &&
    (if accept then banished.length == 1 && inHand.any (fun id =>
      (finished.cardDefOf? id).any (·.id == drawn.id))
    else banished.isEmpty && inHand == [payment])

#guard equipAndBuff == some true
#guard attachAndBanish true == some true
#guard attachAndBanish false == some true

end FabTest.Fabricate
