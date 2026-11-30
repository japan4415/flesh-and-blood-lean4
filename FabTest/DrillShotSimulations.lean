module

import FabCards.ARC
import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.ARC
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.DrillShotSimulations

open Fab FabTest.CruSimulationFixtures

private def bow := FabCards.ARC.ARC_040
private def equipment : CardDef :=
  { id := ⟨"drill-armor-fixture"⟩
    front := { name := "Drill armor fixture", types := [.equipment], subtypes := [.head], defense := some 1 } }

private def board (arrow : CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[arrow, bow, equipment]⟩, turn := 4, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 25).setLife opponent 25).setPool payer { resources := 4, actionPoints := 1 }

private def drill (arrow : CardDef) (aimed defended : Bool) : Option Bool := do
  let (armed, _) ← placeCard (board arrow) payer .weapon bow
  let (s, arrowId) ← placeCard armed payer .arsenal arrow
  let (s, own) ← placeCard s payer .head equipment
  let (s, armor) ← placeCard s opponent .head equipment
  let ready := if aimed then updateSingleObject s arrowId (·.addCounterVal .aim 1) else s
  let opening ← runActions ready (⟨.player payer, .playCard arrowId⟩ :: (passBoth ++ passBoth))
  let link ← opening.combat.bind CombatChain.activeLink?
  let guarded ← if defended then runActions opening [⟨.player opponent, .defendCard armor⟩] else some opening
  let guardedLink ← guarded.combat.bind CombatChain.activeLink?
  let hit ← runActions guarded (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let [trigger] ← some hit.pendingTriggers | none
  let choosing ← runActions hit [⟨.player payer, .pickTriggerStart payer⟩]
  let target (id : ObjId) : Action := ⟨.player payer, .pickTrigger trigger.id none (some id)⟩
  let (stacked, events) ← (step 64 choosing (target armor)).toOption
  let [layer] ← some (stacked.zone .stack) | none
  let resolved ← runActions stacked passBoth
  let base := (arrow.front.power.getD 0).toNat
  return linkHasKeyword opening link (.piercing 1) == aimed &&
    linkAttackPower opening link == base &&
    linkAttackPower guarded guardedLink == base + (if aimed && defended then 1 else 0) &&
    !(legalActions choosing).contains (target own) && events.contains (.targetedEquipment layer armor) &&
    (resolved.obj? armor).any (fun obj => obj.counterCount .minusOneDefense == 1) &&
    (resolved.obj? own).any (fun obj => obj.counterCount .minusOneDefense == 0)

#guard [FabCards.DYN.DYN_156_R, FabCards.DYN.DYN_157_Y, FabCards.DYN.DYN_158_B].all fun card =>
  [true, false].all fun aimed => [true, false].all fun defended => drill card aimed defended == some true

end FabTest.DrillShotSimulations
