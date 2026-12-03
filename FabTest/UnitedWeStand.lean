module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.UnitedWeStand

open Fab FabCards FabTest.CruSimulationFixtures

private def hero (name : String) : CardDef := {
  id := ⟨"United We Stand fixture " ++ name⟩
  front := { name, types := [.hero] } }

private def attack : CardDef := {
  id := ⟨"United We Stand fixture attack"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 3
    defense := some 3, cost := some { actionPoints := 1 } } }

private def scenario (name : String) (token : CardDef) : Option Bool := do
  let defending := hero name
  let attacking := hero "Bravo, Showstopper"
  let s : GameState := {
    config := .ccDuel, cards := ⟨[DTD.DTD_079_Y, attacking, defending, attack, token, WTR.WTR_075]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, _) ← placeCard s payer .hero attacking
  let (s, _) ← placeCard s opponent .hero defending
  let (s, incoming) ← placeInHand s payer attack
  let (s, unity) ← placeInHand s opponent DTD.DTD_079_Y
  let (s, companion) ← placeInHand s opponent attack
  let blocking ← runActions s (⟨.player payer, .playCard incoming⟩ :: passBoth ++ passBoth)
  let queued ← runActions blocking [⟨.player opponent, .defendCard unity⟩,
    ⟨.player opponent, .defendCard companion⟩, ⟨.player opponent, .defendDone⟩]
  let settled ← resolveSingleTrigger queued
  return DTD.DTD_079_Y.wfBool && controlledPermanentCount settled opponent token.id == 1 &&
    controlledPermanentCount settled payer WTR.WTR_075.id == 0

#guard scenario "Boltyn" DTD.DTD_232 == some true
#guard scenario "Briar, Warden of Thorns" ELE.ELE_109 == some true
#guard scenario "Prism, Sculptor of Arc Light" MON.MON_104 == some true

end FabTest.UnitedWeStand
