module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.SeaEquipmentSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def setup (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel
    cards := ⟨cards⟩
    active := some payer
    turn := 5
    phase := .actionPhase
    turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 2, resources := 6 }

private def act (kind : ActionKind) (player : PlayerId := payer) : Action := ⟨.player player, kind⟩

private def graven (hasCard : Bool) : Option Bool := do
  let equipment := SEA.AGB_005
  let handCard : CardDef := {
    id := ⟨"Graven Test Card"⟩
    front := { name := "Graven Test Card", types := [.action], color := some .red, pitch := some 3 } }
  let (s, chest) ← placeCard (setup [equipment, handCard]) payer .chest equipment
  let (s, id) ← if hasCard then placeInHand s payer handCard else some (s, ⟨s.nextId⟩)
  let offered ← runActions s (act (.activateAbility chest 0) :: passBoth)
  let after ← if hasCard then runActions offered [act (.pickDiscardCard id)] else some offered
  return equipment.wfBool && after.locate chest == none &&
    (after.poolOf payer).resources == (if hasCard then 9 else 6) &&
    (after.zone (.player payer .graveyard)).any (fun id => (after.cardDefOf? id).any (·.id == handCard.id)) == hasCard

private def breakwater : Option Bool := do
  let equipment := SEA.AGB_007
  let ally := SEA.SEA_262_Y
  let (s, legs) ← placeCard (setup [equipment, ally]) payer .legs equipment
  let (s, pirate) ← placeCard s payer .permanent ally
  let attacking ← runActions s (act (.activateAbility pirate 0) :: passBoth)
  let attack ← (attacking.combat.bind CombatChain.activeLink?).bind (·.attack)
  let defending ← runActions attacking passBoth
  let reacting ← runActions defending (act .defendDone opponent :: passBoth)
  let enhanced ← runActions reacting (act (.activateAbility legs 0 (some attack)) :: passBoth)
  let effect ← enhanced.combat.bind CombatChain.activeLink?
  let resolving ← runActions enhanced (passBoth ++ passBoth)
  let closing ← runActions resolving passBoth
  let [trigger] := closing.pendingTriggers | none
  let destroyed ← runActions closing [
    act (.pickTriggerStart trigger.controller), act (.pickTrigger trigger.id) trigger.controller]
  return equipment.wfBool && enhanced.locate legs == none && linkHasKeyword enhanced effect .goAgain &&
    resolving.locate pirate == some .combatChain && (resolving.poolOf payer).actionPoints == 2 &&
    destroyed.locate pirate == none &&
    (destroyed.zone (.player payer .graveyard)).any (fun id => (destroyed.cardDefOf? id).any (·.id == ally.id))

#guard graven true == some true
#guard graven false == some true
#guard breakwater == some true

end FabTest.SeaEquipmentSimulations
