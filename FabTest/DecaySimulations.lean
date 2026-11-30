module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.DecaySimulations

open Fab FabTest.CruSimulationFixtures

private def cleric := FabCards.IAR.IAR_084_R
private def plowman := FabCards.IAR.IAR_087_R
private def looter := FabCards.IAR.IAR_063_R
private def spare := FabCards.WTR.WTR_203_R

private def matchState : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[cleric, plowman, looter, spare]⟩,
      active := some payer, turn := 6, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 21).setLife opponent 25).setPool payer { resources := 3, actionPoints := 1 }

private def beginEnd (s : GameState) (p : PlayerId) : Option GameState :=
  ((advance 64 { s with active := some p, pending := [.endPhaseStart p] } []).toOption).map Prod.fst

private def decayOneEnd (s : GameState) : Option GameState := do
  let scheduled ← beginEnd s payer
  let [trigger] := scheduled.pendingTriggers | none
  runActions scheduled [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]

private def allyLife (s : GameState) (id : ObjId) : Option Int :=
  (s.obj? id).bind (·.life)

private def lifeAndDeath : Option Bool := do
  let (initial, own) ← placeCard matchState payer .permanent cleric
  let otherPhase ← beginEnd initial opponent
  let first ← decayOneEnd initial
  let damaged := updateSingleObject first own (fun o => { o with life := some 1 })
  let healed := resetAlliesLife damaged
  let second ← decayOneEnd healed
  let third ← decayOneEnd second
  let grave := third.zone (.player payer .graveyard)
  return otherPhase.pendingTriggers.isEmpty &&
    allyLife first own == some 2 && allyLife healed own == some 2 && allyLife second own == some 1 &&
    (first.obj? own).any (fun card => card.counterCount decayLifeCounter == 1) &&
    (second.obj? own).any (fun card => card.counterCount decayLifeCounter == 2) &&
    (third.locate own).isNone && grave.any (fun id => (third.cardDefOf? id).any (·.id == cleric.id))

#guard lifeAndDeath == some true

private def utility (card : CardDef) (resources : Bool) : Option Bool := do
  let (s, id) ← placeCard matchState payer .permanent card
  let activate : Action := ⟨.player payer, .activateAbility id 0⟩
  let used ← runActions s (activate :: passBoth)
  return (used.obj? id).any (·.tapped) && !(legalActions used).contains activate &&
    (used.poolOf payer).resources == (if resources then 4 else 3) &&
    (used.poolOf payer).actionPoints == 1 && used.lifeOf payer == (if resources then 21 else 22)

#guard utility cleric false == some true
#guard utility plowman true == some true

private def loot : Option Bool := do
  let (s, id) ← placeCard matchState payer .permanent looter
  let (s, discarded) ← placeInHand s payer spare
  let (s, _) ← placeCard s payer .deck plowman
  let choose ← runActions s (⟨.player payer, .activateAbility id 0⟩ :: passBoth)
  let loaded ← runActions choose [⟨.player payer, .pickDiscardCard discarded⟩]
  let [card] := loaded.zone (.player payer .hand) | none
  return (loaded.obj? id).any (·.tapped) && (loaded.cardDefOf? card).any (·.id == plowman.id) &&
    (loaded.zone (.player payer .graveyard)).length == 1 && loaded.locate discarded == none

#guard loot == some true

end FabTest.DecaySimulations
