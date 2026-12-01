module

import FabCards.DYN
import FabCards.FST
import FabCards.IAR
import FabCards.MST
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabCards.FST
meta import FabCards.IAR
meta import FabCards.MST
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.PitchPaidBondSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def pitchFixture (label : String) (talents : List Supertype) (attack : Bool) (rate : Nat) : CardDef :=
  { id := ⟨"pitch-payment-fixture-" ++ label⟩
    front := {
      name := label, types := [.action], supertypes := talents
      subtypes := if attack then [.attack] else []
      pitch := some rate
      color := some (if rate == 1 then .red else .blue) } }

private def earth := pitchFixture "Earth" [.talent .earth] true 1
private def generic := pitchFixture "Generic" [.generic] false 3
private def ice := pitchFixture "Ice" [.talent .ice] true 3

private def board (cards : List CardDef) (resources : Nat) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [earth, generic, ice, ARC.runechantToken,
      TCC.TCC_105, ELE.ELE_111, ELE.ELE_109, ELE.ELE_110]⟩,
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources }

private def forceResourceCost (card : CardDef) (cost : Nat) : CardDef :=
  { card with front := { card.front with cost := (card.front.cost).map (fun costSpec =>
      { costSpec with resources := cost }) } }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩
private def pitch (id : ObjId) : Action := ⟨.player payer, .pitchCard id⟩

private def strongWood (card : CardDef) (payEarth : Bool) : Option Bool := do
  let card := forceResourceCost card 1
  let (s, id) ← placeInHand (board [card] (if payEarth then 0 else 1)) payer card
  let (s, material) ← placeInHand s payer earth
  let observed := { s with pitchedCardFacesThisTurn := [(payer, earth.front)] }
  let announced ← runActions observed (play id :: if payEarth then [pitch material] else [])
  let attacking ← runActions announced passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  return link.pitchedForPlay == (if payEarth then [earth.front] else []) &&
    linkAttackPower attacking link == (card.front.power.getD 0).toNat + (if payEarth then 1 else 0)

#guard [FST.TER_012_R, FST.TER_016_Y].all fun card =>
  strongWood card true == some true && strongWood card false == some true

private def logFall (card : CardDef) (payEarth : Bool) : Option Bool := do
  let card := forceResourceCost card 1
  let (s, id) ← placeInHand (board [card] 0) payer card
  let (s, material) ← placeInHand s payer (if payEarth then earth else generic)
  let attacking ← runActions s ([play id, pitch material] ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return linkHasKeyword attacking link .overpower == payEarth

#guard [FST.TER_011_R, FST.TER_015_Y].all fun card =>
  logFall card true == some true && logFall card false == some true

private def seeds (card : CardDef) (count : Nat) (payEarth : Bool) : Option Bool := do
  let card := forceResourceCost card 1
  let (s, id) ← placeInHand (board [card] 0) payer card
  let (s, material) ← placeInHand s payer (if payEarth then earth else generic)
  let after ← runActions s ([play id, pitch material] ++ passBoth)
  return controlledPermanentCount after payer TCC.TCC_105.id == count + (if payEarth then 1 else 0)

#guard [(FST.TER_018_Y, 2), (FST.TER_025_B, 1), (PEN.PEN_201_R, 3)].all fun (card, count) =>
  seeds card count true == some true && seeds card count false == some true

private def duet (card : CardDef) : Option Bool := do
  let card := forceResourceCost card 4
  let (s, id) ← placeInHand (board [card] 0) payer card
  let (s, one) ← placeInHand s payer earth
  let (s, two) ← placeInHand s payer generic
  let attacking ← runActions s ([play id, pitch one, pitch two] ++ passBoth)
  let [trigger] := attacking.pendingTriggers | none
  let resolved ← runActions attacking ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let link ← resolved.combat.bind CombatChain.activeLink?
  return link.pitchedForPlay == [earth.front, generic.front] &&
    linkAttackPower resolved link == (card.front.power.getD 0).toNat + 2 &&
    controlledPermanentCount resolved payer ARC.runechantToken.id == 2

#guard [DYN.DYN_176_R, DYN.DYN_177_Y, DYN.DYN_178_B].all fun card => duet card == some true

private def frost : Option Bool := do
  let card := forceResourceCost PEN.PEN_211_R 1
  let (s, id) ← placeInHand (board [card] 0) payer card
  let (s, material) ← placeInHand s payer ice
  let casting ← runActions s ([play id, ⟨.player payer, .pickHeroTarget opponent⟩, pitch material] ++ passBoth)
  return controlledPermanentCount casting opponent ELE.ELE_111.id == 1 &&
    controlledPermanentCount casting payer ELE.ELE_111.id == 0

#guard frost == some true

end FabTest.PitchPaidBondSimulations
