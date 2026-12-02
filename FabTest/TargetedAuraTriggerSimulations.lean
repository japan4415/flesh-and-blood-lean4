module

import FabCards.EVR
import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.TargetedAuraTriggerSimulations

open Fab FabTest.CruSimulationFixtures

private def card (name : String) (subtype : Subtype) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], subtypes := [subtype] } }

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 5,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 2, resources := 5 }

private def hit (s : GameState) (attack : ObjId) : Option GameState := do
  let incoming ← runActions s (⟨.player payer, .playCard attack⟩ :: (passBoth ++ passBoth))
  runActions incoming (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def scenario (attack : CardDef) (runechant removeTarget : Bool) : Option Bool := do
  let aura := card "Test eligible aura" .aura
  let item := card "Test ineligible item" .item
  let rune := FabCards.ARC.ARC_112
  let (s, id) ← placeInHand (board [attack, aura, item, rune]) payer attack
  let (s, own) ← placeCard s payer .permanent aura
  let (s, other) ← placeCard s opponent .permanent item
  let noTargets ← hit s id
  let (s, first) ← placeCard s opponent .permanent aura
  let (s, second) ← placeCard s opponent .permanent aura
  let dealt ← hit s id
  let [trigger] ← some dealt.pendingTriggers | none
  let choosing ← runActions dealt [⟨.player payer, .pickTriggerStart payer⟩]
  let target (id : ObjId) : Action := ⟨.player payer, .pickTrigger trigger.id none (some id)⟩
  let (stacked, events) ← (step 64 choosing (target first)).toOption
  let [layer] ← some (stacked.zone .stack) | none
  let ready := if removeTarget then (destroyObject stacked first).1 else stacked
  let resolved ← runActions ready passBoth
  let hasRune := (resolved.zone (.player payer .permanent)).any fun id =>
    (resolved.cardDefOf? id).any (·.id == rune.id)
  return noTargets.pendingTriggers.isEmpty && dealt.lifeOf opponent < 40 &&
    !(legalActions choosing).contains (target own) && !(legalActions choosing).contains (target other) &&
    (legalActions choosing).contains (target second) && events.contains (.targetedAura layer first) &&
    (resolved.locate first).isNone && (resolved.zone (.player opponent .permanent)).contains second &&
    hasRune == (runechant && !removeTarget)

#guard [false, true].all fun removeTarget =>
  scenario FabCards.EVR.EVR_104_R true removeTarget == some true &&
  scenario FabCards.OMN.OMN_087_R false removeTarget == some true

end FabTest.TargetedAuraTriggerSimulations
