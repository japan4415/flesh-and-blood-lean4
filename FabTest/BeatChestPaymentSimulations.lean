module

import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.BeatChestPaymentSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def hefty : CardDef :=
  { id := ⟨"beat-chest-fixture-hefty"⟩
    front := { name := "Fixture heavy attack", types := [.action], subtypes := [.attack],
               supertypes := [.class_ .brute], pitch := some 3, power := some 6,
               cost := some { actionPoints := 1 } } }

private def lighter : CardDef :=
  { hefty with
    id := ⟨"beat-chest-fixture-lighter"⟩
    front := { hefty.front with power := some 5 } }

private def board (cards : List CardDef) (resources : Nat := 10) : GameState :=
  let start : GameState := {
    config := .ccDuel, cards := ⟨[hefty, lighter, TCC.TCC_105, HVY.HVY_240] ++ cards⟩,
    active := some payer, turn := 3, turnOrder := [payer, opponent],
    phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 2, resources }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩
private def choose (accept : Bool) : Action := ⟨.player payer, .pickMay accept⟩
private def spendHand (id : ObjId) : Action := ⟨.player payer, .pickHandCostCard id⟩

private def resolveOne (s : GameState) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def paysAndProduces (card reward : CardDef) : Option Bool := do
  let (ready, source) ← placeInHand (board [card] 0) payer card
  let (ready, discard) ← placeInHand ready payer hefty
  let (ready, pitch) ← placeInHand ready payer lighter
  let choosing ← runActions ready [play source]
  let accepted ← runActions choosing [choose true]
  let available := legalActions accepted
  let pitched ← runActions accepted [⟨.player payer, .pitchCard pitch⟩]
  let paid ← runActions pitched [spendHand discard]
  let attack ← runActions paid passBoth
  let resolved ← resolveOne attack
  return available.contains ⟨.player payer, .pitchCard pitch⟩ &&
    !available.contains ⟨.player payer, .pitchCard discard⟩ &&
    accepted.beatenChestThisTurn.isEmpty && pitched.beatenChestThisTurn.isEmpty &&
    resolved.beatenChestThisTurn == [payer] && (resolved.zone (.player payer .graveyard)).length == 1 &&
    controlledPermanentCount resolved payer reward.id == 1

#guard [HVY.HVY_026_R, HVY.HVY_027_Y, HVY.HVY_028_B].all fun card => paysAndProduces card HVY.HVY_240 == some true
#guard [HVY.HVY_035_R, HVY.HVY_036_Y, HVY.HVY_037_B].all fun card => paysAndProduces card TCC.TCC_105 == some true

private def cancels : Option Bool := do
  let card := HVY.HVY_026_R
  let (ready, source) ← placeInHand (board [card] 0) payer card
  let (ready, discard) ← placeInHand ready payer hefty
  let (ready, pitch) ← placeInHand ready payer lighter
  let pitched ← runActions ready [play source, choose true, ⟨.player payer, .pitchCard pitch⟩]
  let restored ← runActions pitched [⟨.player payer, .cancelPlay⟩]
  return restored.beatenChestThisTurn.isEmpty && restored.pitchedCardFacesThisTurn.isEmpty &&
    restored.zone (.player payer .hand) == ready.zone (.player payer .hand) &&
    (restored.zone (.player payer .hand)).contains discard

#guard cancels == some true

private def intimidates (card : CardDef) (pay : Bool) : Option Bool := do
  let (ready, source) ← placeInHand (board [card]) payer card
  let (ready, discard) ← placeInHand ready payer hefty
  let (ready, _) ← placeInHand ready opponent lighter
  let paid ← runActions ready ([play source, choose pay] ++ if pay then [spendHand discard] else [])
  let attack ← runActions paid passBoth
  let resolved ← if pay then resolveOne attack else some attack
  return resolved.beatenChestThisTurn.contains payer == pay &&
    (resolved.zone (.player opponent .banished)).length == (if pay then 1 else 0) &&
    (resolved.zone (.player opponent .hand)).length == (if pay then 0 else 1)

#guard [HVY.HVY_023_R, HVY.HVY_024_Y, HVY.HVY_025_B].all fun card => intimidates card true == some true
#guard intimidates HVY.HVY_023_R false == some true

private def bellow (card : CardDef) (prior : Bool) (amount : Nat) : Option Bool := do
  let prepared := { (board [card]) with beatenChestThisTurn := if prior then [payer] else [opponent] }
  let (ready, action) ← placeInHand prepared payer card
  let (ready, nextAttack) ← placeInHand ready payer lighter
  let paid ← runActions ready (play action :: passBoth)
  let attack ← runActions paid (play nextAttack :: passBoth)
  let link ← attack.combat.bind CombatChain.activeLink?
  return linkAttackPower attack link == 5 + amount &&
    ((paid.poolOf payer).actionPoints == (ready.poolOf payer).actionPoints)

#guard [(HVY.HVY_041_R,3), (HVY.HVY_042_Y,2), (HVY.HVY_043_B,1)].all fun (card, base) =>
  bellow card false base == some true && bellow card true (base + 2) == some true

private def beatChestTrigger : CardDef :=
  { id := ⟨"beat-chest-fixture-on-beat-chest"⟩
    front := {
      name := "Fixture beat-chest trigger", types := [.token], subtypes := [.item]
      abilities := [.triggered .onBeatChest false none none {
        body := .prim (.createToken .controller TCC.TCC_105.id 1) }] } }

private def resolveAllFuel (state : GameState) : Nat → Option GameState
  | 0 => none
  | fuel + 1 =>
    match state.pendingTriggers with
    | [] => some state
    | trigger :: _ =>
      match runActions state ([⟨.player payer, .pickTriggerStart payer⟩,
        ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth) with
      | none => none
      | some next => resolveAllFuel next fuel

private def triggersOnBeatChest (pay : Bool) : Option Bool := do
  let card := HVY.HVY_026_R
  let (ready, source) ← placeInHand (board [card, beatChestTrigger]) payer card
  let (ready, _) ← placeCard ready payer .permanent beatChestTrigger
  let (ready, discard) ← placeInHand ready payer hefty
  let paid ← runActions ready ([play source, choose pay] ++ if pay then [spendHand discard] else [])
  let resolved ← resolveAllFuel paid 8
  return controlledPermanentCount resolved payer TCC.TCC_105.id == (if pay then 1 else 0)

#guard triggersOnBeatChest true == some true && triggersOnBeatChest false == some true

end FabTest.BeatChestPaymentSimulations
