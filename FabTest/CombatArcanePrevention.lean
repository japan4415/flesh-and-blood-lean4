module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.CombatArcanePrevention

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, active := some payer, turnOrder := [payer, opponent]
      turn := 4, phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 5, actionPoints := 3 }

private def spell : CardDef :=
  { id := ⟨"combat-arcane-prevention-instant"⟩
    front := { name := "Fixture instant", types := [.instant], cost := some {},
               playEffect := some { body := .prim (.dealDamage .arcane (.seated payer) (.const 2)) } } }

private def defendAttack : CardDef :=
  { id := ⟨"combat-arcane-prevention-attack"⟩
    front := { name := "Fixture attack", types := [.action], subtypes := [.attack]
               power := some 4, cost := some { actionPoints := 1 }, defense := some 3 } }

private def answer (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (passBoth.take 1 ++ [⟨.player opponent, .playCard id⟩] ++ passBoth.reverse)

private def stacking (card : CardDef) (enterChain : Bool) : Option Bool := do
  let (s, source) ← placeInHand (board [card, spell]) payer card
  let (s, first) ← placeInHand s opponent spell
  let (s, second) ← placeInHand s opponent spell
  let ready ← runActions s ([⟨.player payer, .playCard source⟩] ++ if enterChain then passBoth else [])
  let firstDone ← answer ready first
  let secondDone ← answer firstDone second
  let physical := (applyDamageWithPrevention secondDone payer .physical 2).1
  let rivalArcane := (applyDamageWithPrevention secondDone opponent .arcane 2).1
  return card.wfBool && firstDone.lifeOf payer == 29 && secondDone.lifeOf payer == 28 &&
    physical.lifeOf payer == 26 && rivalArcane.lifeOf opponent == 28 &&
    (if enterChain then !(secondDone.zone .combatChain).isEmpty else !(secondDone.zone .stack).isEmpty)

private def defending (card : CardDef) : Option Bool := do
  let initial := board [card, defendAttack]
  let initial := { initial.setPool opponent { resources := 5, actionPoints := 3 } with
    active := some opponent, pending := [.priority opponent 0] }
  let (s, attack) ← placeInHand initial opponent defendAttack
  let (s, defender) ← placeInHand s payer card
  let idle := (applyDamageWithPrevention s payer .arcane 2).1
  let ready ← runActions s (⟨.player opponent, .playCard attack⟩ :: passBoth.reverse ++ passBoth.reverse)
  let defending ← runActions ready [⟨.player payer, .defendCard defender⟩]
  let current ← defending.combat.bind CombatChain.activeLink?
  let [id] := current.defending | none
  let shielded := (applyDamageWithPrevention defending payer .arcane 2).1
  let moved := (destroyObjToGraveyard shielded id).1
  let after := (applyDamageWithPrevention moved payer .arcane 2).1
  return card.wfBool && idle.lifeOf payer == 28 && shielded.lifeOf payer == 29 &&
    after.lifeOf payer == 27

#guard [FabCards.OMN.OMN_088_R, FabCards.OMN.OMN_089_Y, FabCards.OMN.OMN_090_B].all fun card =>
  stacking card false == some true && stacking card true == some true && defending card == some true

end FabTest.CombatArcanePrevention
