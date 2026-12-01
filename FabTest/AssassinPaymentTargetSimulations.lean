module

import FabCards.MPA
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.AssassinPaymentTargetSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def attack (isAssassin : Bool) : CardDef :=
  { id := ⟨"isolation-attack-" ++ toString isAssassin⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack]
      supertypes := if isAssassin then [.class_ .assassin] else [.generic]
      cost := some { actionPoints := 1, resources := 1 }, power := some 3 } }

private def ally : CardDef :=
  { id := ⟨"isolation-test-ally"⟩
    front := { name := "Fixture ally", types := [.action], subtypes := [.ally], life := some 3 } }

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[MPA.AMO_004, card, ally, OUT.OUT_234]⟩
    active := some payer, turn := 7, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 35).setLife opponent 35).setPool payer { actionPoints := 1 }

private def playAttacking (infected isAssassin : Bool) (chooseAlly : Option Bool) : Option Bool := do
  let card := attack isAssassin
  let (s, chest) ← placeCard (board card) payer .chest MPA.AMO_004
  let (s, id) ← placeInHand s payer card
  let (s, creature) ← if chooseAlly.isSome then placeCard s opponent .permanent ally else some (s, ⟨0⟩)
  let s := if infected then createTokens s opponent OUT.OUT_234.id 1 else s
  let prepared ← runActions s (⟨.player payer, .activateAbility chest 0⟩ :: passBoth)
  let play : Action := ⟨.player payer, .playCard id⟩
  let choices := chooseAlly.toList.map fun aimedAtAlly =>
    ⟨.player payer, if aimedAtAlly then .pickObjectTarget creature else .pickHeroTarget opponent⟩
  let paid ← runActions prepared (play :: choices)
  let expected := infected && isAssassin && !(chooseAlly.getD false)
  return (prepared.locate chest).isNone && (paid.zone .stack).length == (if expected then 1 else 0) &&
    (paid.locate id == some (.player payer .hand)) == !expected &&
    (paid.poolOf payer).actionPoints == (if expected then 0 else 1)

#guard playAttacking true true none == some true
#guard playAttacking false true (some false) == some true
#guard playAttacking true true (some false) == some true
#guard playAttacking true true (some true) == some true
#guard playAttacking true false none == some true

end FabTest.AssassinPaymentTargetSimulations
