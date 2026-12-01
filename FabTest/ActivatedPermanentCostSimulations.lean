module

import FabCards.MPA
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabTest.CruSimulationFixtures

namespace FabTest.ActivatedPermanentCostSimulations

open Fab FabTest.CruSimulationFixtures

private def silver := FabCards.EVR.EVR_195

private def attackFace (weapon assassin : Bool) : CardDef :=
  let tags := if assassin then [Supertype.class_ .assassin] else [.generic]
  let activate : Ability := .activated .action false { actionPoints := 1 } [] none false
    { body := .prim .weaponAttack }
  { id := ⟨"mortimer-cost-attack"⟩
    front :=
      { name := "Attack fixture", supertypes := tags, types := if weapon then [.weapon] else [.action],
        subtypes := if weapon then [.oneHanded, .dagger] else [.attack],
        cost := some { actionPoints := 1 }, power := some 2,
        abilities := if weapon then [activate] else [] } }

private def board (hero card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[hero, card, silver]⟩, turn := 4, phase := .actionPhase
      active := some payer, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 26).setLife opponent 26).setPool payer { resources := 5, actionPoints := 1 }

private def exercise (hero : CardDef) (weapon assassin : Bool) (funded : Nat) :
    Option Bool := do
  let attacker := attackFace weapon assassin
  let (s, doctor) ← placeCard (board hero attacker) payer .hero hero
  let (s, source) ← placeCard s payer (if weapon then .weapon else .hand) attacker
  let ready := createTokens (createTokens s payer silver.id funded) opponent silver.id 2
  let start : Action := ⟨.player payer, if weapon then .attackWeapon source else .playCard source⟩
  let reacting ← runActions ready ([start] ++ passBoth ++ passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth)
  let link ← reacting.combat.bind CombatChain.activeLink?
  let use : Action := ⟨.player payer, .activateAbility doctor 1 link.attack⟩
  let available := (legalActions reacting).contains use
  if funded < 2 || !assassin then return !available
  let [first, second] := reacting.zone (.player payer .permanent) | none
  let choosing ← runActions reacting [use, ⟨.player payer, .pickObjectTarget first⟩]
  let rolledBack ← runActions choosing [⟨.player payer, .cancelPlay⟩]
  let paid ← runActions choosing [⟨.player payer, .pickObjectTarget second⟩]
  let after ← runActions paid passBoth
  let active ← after.combat.bind CombatChain.activeLink?
  return available && decide (rolledBack = reacting) && linkHasKeyword after active .goAgain &&
    (after.obj? doctor).any (·.tapped) && controlledPermanentCount after payer silver.id == 0 &&
    controlledPermanentCount after opponent silver.id == 2 &&
    active.attackReactionCount == 1

#guard [FabCards.MPA.MPA_002, FabCards.MPA.MPA_003].all fun hero =>
  [false, true].all fun weapon => exercise hero weapon false 2 == some true &&
    exercise hero weapon true 1 == some true && exercise hero weapon true 2 == some true

end FabTest.ActivatedPermanentCostSimulations
