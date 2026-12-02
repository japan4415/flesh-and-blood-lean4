module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.DynastyPuncturePayoutSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.DYN

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 4, active := some payer,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 3, resources := 8 }

private def puncture (card weapon : CardDef) (bonus : Nat) (block : Bool) : Option Bool := do
  let helmet : CardDef :=
    { id := ⟨"Test equipment for Puncture"⟩
      front := { name := "Test equipment for Puncture", types := [.equipment], subtypes := [.head], defense := some 1 } }
  let (s, sword) ← placeCard (board [card, weapon, helmet]) payer .weapon weapon
  let (s, armor) ← placeCard s opponent .head helmet
  let (s, reaction) ← placeInHand s payer card
  let attack ← runActions s (⟨.player payer, .attackWeapon sword⟩ :: (passBoth ++ passBoth))
  let defended ← if block then runActions attack [⟨.player opponent, .defendCard armor⟩] else some attack
  let ready ← runActions defended (⟨.player opponent, .defendDone⟩ :: passBoth)
  let action : Action := ⟨.player payer, .playCard reaction⟩
  let allowed := (legalActions ready).contains action
  let result ← if allowed then runActions ready (action :: passBoth) else some ready
  let link ← result.combat.bind CombatChain.activeLink?
  let base := (weapon.front.power.getD 0).toNat
  let eligible := weapon.front.subtypes.any ([Subtype.sword, .dagger].contains ·)
  return allowed == eligible && linkAttackPower result link ==
    (base + (if allowed then bonus + (if block then 1 else 0) else 0))

#guard [(DYN_079_R, 3), (DYN_080_Y, 2), (DYN_081_B, 1)].all fun (card, bonus) =>
  [FabCards.WTR.WTR_040, FabCards.WTR.WTR_078, FabCards.WTR.WTR_115].all fun weapon =>
    [false, true].all fun block => puncture card weapon bonus block == some true

private def shuko : Option Bool := do
  let (s, equipment) ← placeCard (board [DYN_046, DYN_065]) payer .arms DYN_046
  let (s, first) ← placeInHand s payer DYN_065
  let (s, second) ← placeInHand s payer DYN_065
  let ready ← runActions s (⟨.player payer, .activateAbility equipment 0⟩ :: passBoth)
  let boosted ← runActions ready (⟨.player payer, .playCard first⟩ :: (passBoth ++ passBoth))
  let boostedLink ← boosted.combat.bind CombatChain.activeLink?
  let resolved ← runActions boosted (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))
  let next ← runActions resolved (⟨.player payer, .playCard second⟩ :: (passBoth ++ passBoth))
  let nextLink ← next.combat.bind CombatChain.activeLink?
  return (ready.locate equipment).isNone && linkAttackPower boosted boostedLink == 2 &&
    linkAttackPower next nextLink == 0

#guard shuko == some true

private def payDay (completed : List PlayerId) : Option Bool := do
  let silver := FabCards.EVR.EVR_195
  let (s, action) ← placeInHand (board [DYN_123_B, silver]) payer DYN_123_B
  let finished ← runActions { s with completedContractsThisTurn := completed }
    (⟨.player payer, .playCard action⟩ :: passBoth)
  let tokens := (finished.zone (.player payer .permanent)).countP fun id =>
    (finished.cardDefOf? id).any (·.id == silver.id)
  return tokens == (if completed.contains payer then 4 else 0)

#guard [[], [opponent], [payer], [payer, payer]].all fun completed => payDay completed == some true

end FabTest.DynastyPuncturePayoutSimulations
