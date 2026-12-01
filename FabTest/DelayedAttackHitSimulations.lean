module

import FabCards.CRU
import FabCards.ELE
import FabCards.EVR
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.CRU
meta import FabCards.ELE
meta import FabCards.EVR
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.DelayedAttackHitSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def hitCard (label : String) (tags : List Supertype) : CardDef :=
  { id := ⟨"delayed-hit-fixture-" ++ label⟩, front := {
      name := label, types := [.action], subtypes := [.attack], supertypes := tags,
      cost := some { actionPoints := 1 }, power := some 4, defense := some 8 } }

private def attack := hitCard "attack" [.generic]
private def ice := hitCard "ice" [.talent .ice]

private def aura : CardDef :=
  { id := ⟨"delayed-hit-fixture-aura"⟩, front := { name := "Test Aura", types := [.action], subtypes := [.aura] } }

private def item (resources : Nat) : CardDef :=
  { id := ⟨"delayed-hit-fixture-item-" ++ toString resources⟩, front := {
      name := "Test Item", types := [.action], subtypes := [.item],
      cost := some { actionPoints := 1, resources } } }

private def board (card : CardDef) : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[card, attack, ice, aura, item 2, item 3, CRU.CRU_197,
      ELE.ELE_111, TCC.TCC_105, WTR.WTR_115]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((state.setLife payer 100).setLife opponent 100).setPool payer { actionPoints := 10, resources := 20 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def prepare (s : GameState) (card : CardDef) (zone : ZoneKind := .hand) : Option GameState := do
  let (s, id) ← placeCard s payer zone card
  runActions s (play id :: passBoth)

private def damage (s : GameState) (effect : Action) (blocked : Bool := false) :
    Option (GameState × Nat) := do
  let (s, block) ← placeInHand s opponent attack
  let defending ← runActions s (effect :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let completed ← runActions defending ((if blocked then [⟨.player opponent, .defendCard block⟩] else []) ++
    [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  return (completed, linkAttackPower defending link)

private def settleTrigger (s : GameState) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def cardHit (s : GameState) (card : CardDef) (blocked : Bool := false) : Option (GameState × Nat) := do
  let (s, id) ← placeInHand s payer card
  damage s (play id) blocked

private def high (card : CardDef) (copper : Nat) : Option Bool := do
  let ready ← prepare (board card) card
  let (miss, _) ← cardHit ready attack true
  let next ← runActions miss passBoth
  let (first, _) ← cardHit next attack
  let rewarded ← settleTrigger first
  let next ← runActions rewarded passBoth
  let (second, _) ← cardHit next attack
  return miss.pendingTriggers.isEmpty && !miss.delayedTriggers.isEmpty &&
    second.pendingTriggers.isEmpty && controlledPermanentCount second payer CRU.CRU_197.id == copper

#guard [(EVR.EVR_164_R,6), (EVR.EVR_165_Y,4), (EVR.EVR_166_B,2)].all fun (card, amount) =>
  high card amount == some true

#guard ELE.ELE_111.front.name == "Frostbite"

private def frost (card : CardDef) (boost tokens : Nat) (repeats : Bool) : Option Bool := do
  let ready ← prepare (board card) card
  let (first, power) ← cardHit ready ice
  let paid ← settleTrigger first
  let next ← runActions paid passBoth
  let (second, _) ← cardHit next ice
  let final ← if repeats then settleTrigger second else some second
  return power == 4 + boost && final.pendingTriggers.isEmpty &&
    controlledPermanentCount final opponent ELE.ELE_111.id == (if repeats then tokens * 2 else tokens)

#guard [(ELE.ELE_151_R,3), (ELE.ELE_152_Y,2), (ELE.ELE_153_B,1)].all fun (card, power) =>
  frost card power 1 true == some true
#guard [(ELE.ELE_163_R,3), (ELE.ELE_164_Y,2), (ELE.ELE_165_B,1)].all fun (card, count) =>
  frost card 0 count false == some true

private def copperFromWeapon (card : CardDef) (power copper : Nat) : Option Bool := do
  let (armed, weapon) ← placeCard (board card) payer .weapon WTR.WTR_115
  let ready ← prepare armed card
  let (hit, damage) ← damage ready ⟨.player payer, .attackWeapon weapon⟩
  let result ← settleTrigger hit
  return damage == (WTR.WTR_115.front.power.getD 0).toNat + power &&
    controlledPermanentCount result payer CRU.CRU_197.id == copper

#guard copperFromWeapon CRU.CRU_084_R 2 2 == some true
#guard [EVR.EVR_066_R, EVR.EVR_067_Y, EVR.EVR_068_B].all fun card =>
  copperFromWeapon card 0 1 == some true

private def smash (card : CardDef) (boost : Nat) : Option Bool := do
  let (ready, cheap) ← placeCard (board card) opponent .permanent (item 2)
  let (ready, costly) ← placeCard ready opponent .permanent (item 3)
  let ready ← prepare ready card .arsenal
  let (hit, power) ← cardHit ready attack
  let choosing ← settleTrigger hit
  let declined ← runActions choosing [⟨.player payer, .pickMode 0⟩]
  let destroyed ← runActions choosing [⟨.player payer, .pickMode 1⟩]
  return power == 4 + boost && (declined.locate cheap).isSome &&
    (destroyed.locate cheap).isNone && (destroyed.locate costly).isSome

#guard [(EVR.EVR_170_R,3), (EVR.EVR_171_Y,2), (EVR.EVR_172_B,1)].all fun (card, boost) =>
  smash card boost == some true

private def badBreath (card : CardDef) (number : Nat) : Option Bool := do
  let (ready, _) ← placeInHand (board card) opponent attack
  let (ready, id) ← placeInHand ready payer card
  let intimidated ← runActions ready ([play id, ⟨.player payer, .pickHeroTarget opponent⟩] ++ passBoth)
  let (hit, _) ← cardHit intimidated attack
  let done ← settleTrigger hit
  return (intimidated.zone (.player opponent .banished)).length == 1 &&
    controlledPermanentCount done payer TCC.TCC_105.id == number

#guard [(PEN.PEN_306_R,3), (PEN.PEN_307_Y,2), (PEN.PEN_308_B,1)].all fun (card, count) =>
  badBreath card count == some true

end FabTest.DelayedAttackHitSimulations
