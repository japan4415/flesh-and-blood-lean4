module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.OutDaggerEffectSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.OUT

private def simpleAttack (power : Nat) : CardDef :=
  { id := ⟨"Test attack for Outsiders dagger effects"⟩
    front :=
      { name := "Test attack for Outsiders dagger effects", types := [.action], subtypes := [.attack]
        power := some (Int.ofNat power), defense := some 3, cost := some { actionPoints := 1 } } }

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 4, active := some payer,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 3, resources := 8 }

private def reactions (s : GameState) (attack : ActionKind) : Option GameState := do
  let started ← runActions s (⟨.player payer, attack⟩ :: (passBoth ++ passBoth))
  runActions started (⟨.player opponent, .defendDone⟩ :: passBoth)

private def turnPower (equipment : Bool) : Option Bool := do
  let blade := FabCards.WTR.WTR_078
  let attack := simpleAttack 3
  let engine := if equipment then OUT_141 else OUT_144_B
  let (s, own) ← placeCard (board [blade, attack, engine]) payer .weapon blade
  let (s, other) ← placeCard s opponent .weapon blade
  let (s, spell) ← placeCard s payer (if equipment then .arms else .hand) engine
  let (s, attacker) ← placeInHand s payer attack
  let ready ← if equipment then some s else reactions s (.playCard attacker)
  let action := if equipment then ActionKind.activateAbility spell 0 else .playCard spell
  let finished ← runActions ready (⟨.player payer, action⟩ :: passBoth)
  let (ended, _) ← microStep { finished with pending := [.endTurnFinish] }
  return objEffectivePower finished own == some 2 && objEffectivePower finished other == some 1 &&
    objEffectivePower ended own == some 1 && (finished.locate spell).isNone &&
    (finished.poolOf payer).resources == (if equipment then 6 else 8)

#guard [false, true].all fun equipment => turnPower equipment == some true

private def sharp (card : CardDef) (bonus power : Nat) (weapon : Bool) : Option Bool := do
  let attack := if weapon then FabCards.WTR.WTR_078 else simpleAttack power
  let (s, attackId) ← placeCard (board [attack, card]) payer (if weapon then .weapon else .hand) attack
  let (s, spell) ← placeInHand s payer card
  let ready ← reactions s (if weapon then .attackWeapon attackId else .playCard attackId)
  let use : Action := ⟨.player payer, .playCard spell⟩
  if !weapon && 2 < power then return !(legalActions ready).contains use
  let declaring ← runActions ready [use]
  let mode := if weapon then 0 else 1
  let unavailable := ⟨Actor.player payer, ActionKind.pickMode (1 - mode)⟩
  let outcome ← runActions declaring (⟨.player payer, .pickMode mode⟩ :: passBoth)
  let link ← outcome.combat.bind CombatChain.activeLink?
  return !(legalActions declaring).contains unavailable &&
    linkAttackPower outcome link == (if weapon then 1 else power) + bonus

#guard [(OUT_154_R, 3), (OUT_155_Y, 2), (OUT_156_B, 1)].all fun (card, bonus) =>
  sharp card bonus 0 true == some true &&
    [1, 2, 3].all fun power => sharp card bonus power false == some true

private def stabWound (flicks : Nat) : Option Bool := do
  let (s, card) ← placeInHand (board [OUT_142_B]) payer OUT_142_B
  let window ← reactions s (.playCard card)
  let hit ← runActions window passBoth
  let chain ← hit.combat
  let active ← chain.activeLink?
  let prior := { active with attack := none, hitWeaponSubtypes := [.dagger], flickedDaggerHits := [] }
  let present := { active with flickedDaggerHits := (List.range flicks).map (fun n => ⟨100 + n⟩) }
  let damaged := { hit with combat := some { chain with links := [present, prior] } }
  let resolved ← resolveSingleTrigger damaged
  return hit.lifeOf opponent == 38 && resolved.lifeOf opponent == 37 - Int.ofNat flicks &&
    resolved.damageDealtThisTurn payer == 2

#guard [0, 1, 3].all fun count => stabWound count == some true

end FabTest.OutDaggerEffectSimulations
