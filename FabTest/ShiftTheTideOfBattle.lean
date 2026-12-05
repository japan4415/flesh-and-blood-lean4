module

import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.ShiftTheTideOfBattle

open Fab FabCards FabTest.CruSimulationFixtures

private def reaction := HVY.HVY_102_Y
private def agility := HVY.HVY_240

private def strike (tag : ClassType) : CardDef := {
  id := ⟨"Shift Fixture"⟩, front := {
    name := "Shift Fixture", types := [.action], subtypes := [.attack], supertypes := [.class_ tag],
    cost := some { actionPoints := 1 }, power := some 3 } }

private def board (attack : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[attack, reaction, agility]⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def ready (tag : ClassType) : Option (GameState × ObjId × ObjId) := do
  let fixture := strike tag
  let (s, card) ← placeInHand (board fixture) payer fixture
  let (s, trick) ← placeInHand s payer reaction
  let attacking ← runActions s (act (.playCard card) :: passBoth ++ passBoth)
  let attack ← attacking.combat.bind CombatChain.activeLink? >>= (·.attack)
  let ready ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth)
  return (ready, attack, trick)

private def pump (s : GameState) (attack : ObjId) : GameState :=
  let boost : ContinuousEffect := {
    id := 999, source := attack, controller := payer, target := .obj attack,
    op := .addPower 1, timestamp := ⟨s.nextTimestamp⟩ }
  { s with activeEffects := boost :: s.activeEffects }

private def trigger (invalidate : Bool) : Option Bool := do
  let (unbuffed, attack, trick) ← ready .warrior
  let (ninja, ninjaAttack, ninjaTrick) ← ready .ninja
  let buffed := pump unbuffed attack
  let paid ← runActions buffed [act (.playCard trick), act (.pickObjectTarget attack)]
  let stillValid := if invalidate then { paid with activeEffects := paid.activeEffects.filter (·.id != 999) } else paid
  let watching ← runActions stillValid passBoth
  let link ← watching.combat.bind CombatChain.activeLink?
  let irrelevant := recordCombatStatGain watching watching [.damageDealt payer .arcane 1, .damageDealt opponent .arcane 0]
  let hit ← runActions watching passBoth
  let resolved ← if invalidate then some hit else resolveSingleTrigger hit
  let again := recordCombatStatGain resolved resolved [.damageDealt opponent .arcane 1]
  return reaction.wfBool && !(legalActions unbuffed).contains (act (.playCard trick)) &&
    !(legalActions (pump ninja ninjaAttack)).contains (act (.playCard ninjaTrick)) &&
    linkHasKeyword watching link .goAgain == !invalidate &&
    (irrelevant.delayedTriggers.any (fun t => t.watch == .heroDamageThisTurn .firstOpposing watching.turn)) ==
      !invalidate &&
    !(hit.delayedTriggers.any (fun t => t.watch == .heroDamageThisTurn .firstOpposing hit.turn)) &&
    controlledPermanentCount resolved payer agility.id == (if invalidate then 0 else 1) &&
    again.pendingTriggers.isEmpty

private def cannotReactToAllyAttack : Option Bool := do
  let ally : CardDef := {
    id := ⟨"Shift Warrior Ally"⟩, front := {
      name := "Shift Warrior Ally", types := [.action], subtypes := [.ally],
      supertypes := [.class_ .warrior], power := some 3, life := some 3,
      abilities := [.activated .action false { actionPoints := 1 } [] none false { body := .prim .allyAttack }] } }
  let (s, source) ← placeCard (board ally) payer .permanent ally
  let (s, trick) ← placeInHand s payer reaction
  let attacking ← runActions s (act (.activateAbility source 0) :: passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let layer ← link.attack
  let reacting ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth)
  let buffed := pump reacting (link.attackSource.getD source)
  return (attacksAboveBasePower buffed).contains layer &&
    !(legalActions buffed).contains (act (.playCard trick))

#guard cannotReactToAllyAttack == some true
#guard trigger false == some true
#guard trigger true == some true

end FabTest.ShiftTheTideOfBattle
