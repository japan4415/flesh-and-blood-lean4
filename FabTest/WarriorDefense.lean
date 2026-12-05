module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.WarriorDefense

open Fab FabCards FabTest.CruSimulationFixtures

private def opening : CardDef := {
  id := ⟨"Warrior defense fixture opening"⟩
  front := {
    name := "Fixture Opening", types := [.action], subtypes := [.attack], power := some 4
    cost := some { actionPoints := 1 }, keywords := [.goAgain] } }

private def armor : CardDef := {
  id := ⟨"Warrior defense fixture armor"⟩
  front := {
    name := "Fixture Armor", types := [.equipment], subtypes := [.arms]
    defense := some 3, keywords := [.temper] } }

private def fromHand : CardDef := {
  id := ⟨"Warrior defense fixture hand"⟩
  front := { name := "Fixture Hand", types := [.action], defense := some 3 } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[DTD.DTD_205, DTD.DTD_206, opening, armor, fromHand]⟩,
    active := some payer, turn := 3, turnOrder := [payer, opponent], phase := .actionPhase,
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def decimator : Option Bool := do
  let (s, axe) ← placeCard board payer .weapon DTD.DTD_205
  let (s, gear) ← placeCard s opponent .arms armor
  let s := updateSingleObject s gear (·.addCounterVal .minusOneDefense 1)
  let (s, current) ← placeInHand s opponent fromHand
  let (s, initial) ← placeInHand s payer opening
  let first ← runActions s (act (.playCard initial) :: passBoth ++ passBoth)
  let between ← runActions first ([defend (.defendCard gear), defend .defendDone] ++ passBoth ++ passBoth ++ passBoth)
  let second ← runActions between (act (.attackWeapon axe) :: passBoth ++ passBoth)
  let waiting ← runActions second [defend (.defendCard current), defend .defendDone]
  let [trigger] := waiting.pendingTriggers | none
  let active ← waiting.combat.bind CombatChain.activeLink?
  let [guarding] := active.defending | none
  let order ← runActions waiting [act (.pickTriggerStart payer)]
  let select (id : ObjId) := act (.pickTrigger trigger.id none (some id))
  let resolved ← runActions order (select gear :: passBoth)
  let gearDefense := (resolved.characteristics gear).bind (·.baseDefense)
  let link ← resolved.combat.bind CombatChain.activeLink?
  let repeated := queueCardTriggers resolved (attackDefendedTriggers resolved link.defending)
  let finished := (closeCombatChainStep resolved).1
  return DTD.DTD_205.wfBool && (order.poolOf payer).resources == 0 &&
    (legalActions order).contains (select gear) && (legalActions order).contains (select guarding) &&
    !(legalActions order).contains (select axe) && gearDefense == some 2 &&
    (resolved.characteristics gear).any (·.defense == some 1) &&
    linkTotalDefense resolved link == 3 && repeated.pendingTriggers.isEmpty && (finished.locate gear).isNone

private def bastion (together : Bool) : Option Bool := do
  let (s, gear) ← placeCard board opponent .weapon DTD.DTD_206
  let (s, companion) ← placeInHand s opponent fromHand
  let (s, initial) ← placeInHand s payer opening
  let attacking ← runActions s (act (.playCard initial) :: passBoth ++ passBoth)
  let declarations := [defend (.defendCard gear)] ++ (if together then [defend (.defendCard companion)] else [])
  let waiting ← runActions attacking (declarations ++ [defend .defendDone])
  let defended ← if together then resolveSingleTrigger waiting else some waiting
  let link ← defended.combat.bind CombatChain.activeLink?
  let finished := (closeCombatChainStep defended).1
  return DTD.DTD_206.wfBool && waiting.pendingTriggers.length == (if together then 1 else 0) &&
    linkTotalDefense defended link == (if together then 5 else 1) &&
    (finished.locate gear == some (.player opponent .weapon)) == together &&
    (!together || (finished.characteristics gear).any (·.defense == some 1))

#guard decimator == some true
#guard bastion true == some true
#guard bastion false == some true

end FabTest.WarriorDefense
