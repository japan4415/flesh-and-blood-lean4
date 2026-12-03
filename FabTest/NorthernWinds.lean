module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.NorthernWinds

open Fab FabCards FabTest.CruSimulationFixtures

private def armor : CardDef := {
  id := ⟨"Northern Winds fixture armor"⟩
  front := { name := "Fixture Armor", types := [.equipment], subtypes := [.chest] } }

private def item : CardDef := {
  id := ⟨"Northern Winds fixture item"⟩
  front := { name := "Fixture Item", types := [.action], subtypes := [.item] } }

private def ally : CardDef := {
  id := ⟨"Northern Winds fixture ally"⟩
  front := { name := "Fixture Ally", types := [.action], subtypes := [.ally], life := some 5 } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[armor, item, ally, DTD.DTD_197_B]⟩
    active := some payer, turn := 3, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario : Option Bool := do
  let (s, ownArmor) ← placeCard board payer .chest armor
  let (s, theirArmor) ← placeCard s opponent .chest armor
  let (s, ownItemA) ← placeCard s payer .permanent item
  let (s, ownItemB) ← placeCard s payer .permanent item
  let (s, ownAlly) ← placeCard s payer .permanent ally
  let (s, theirItem) ← placeCard s opponent .permanent item
  let (s, cast) ← placeInHand s payer DTD.DTD_197_B
  let selecting ← runActions s (act (.playCard cast) :: passBoth)
  let partlyChosen ← runActions selecting [act (.pickMode 0), act (.pickMode 0), act (.pickMode 0)]
  let settled ← runActions partlyChosen [act (.pickMode 1), act (.pickMode 0)]
  let otherTurn := ({ settled with active := some opponent }).startTurnEffects
  let nextTurn := ({ otherTurn with active := some payer }).startTurnEffects
  let chosen := [ownArmor, ownItemA, ownItemB, ownAlly, theirItem].filter settled.isFrozen
  return DTD.DTD_197_B.wfBool && (settled.poolOf payer).actionPoints == 0 &&
    !partlyChosen.isFrozen ownArmor && chosen.length == 4 && settled.isFrozen ownArmor &&
    settled.isFrozen ownAlly && settled.isFrozen theirItem && !settled.isFrozen theirArmor &&
    chosen.all otherTurn.isFrozen && !(chosen.any nextTurn.isFrozen)

#guard scenario == some true

end FabTest.NorthernWinds
