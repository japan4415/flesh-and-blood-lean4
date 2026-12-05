module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.PhantasmDestruction

open Fab FabCards FabTest.CruSimulationFixtures

private def frightmare := UPR.UPR_153_R
private def stilettos := UPR.UPR_152

private def decoy (illusionist : Bool) : CardDef := {
  id := ⟨if illusionist then "Phantasm fixture Illusionist" else "Phantasm fixture non-Illusionist"⟩
  front := {
    name := "Fixture Phantasm", types := [.action], subtypes := [.attack],
    supertypes := if illusionist then [.class_ .illusionist] else [],
    power := some 7, keywords := [.phantasm], cost := some { actionPoints := 1 } } }

private def defender : CardDef := {
  id := ⟨"Phantasm fixture defender"⟩
  front := {
    name := "Fixture Defender", types := [.action], subtypes := [.attack],
    power := some 6, defense := some 3 } }

private def ally : CardDef := {
  id := ⟨"Phantasm fixture ally"⟩
  front := { name := "Fixture Ally", types := [.action], subtypes := [.ally], life := some 3 } }

private def board : GameState :=
  let base : GameState := {
    config := .ccDuel, cards := ⟨[frightmare, stilettos, decoy true, decoy false, defender, ally]⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((base.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def scenario (illusionist accept : Bool) : Option Bool := do
  let (s, boots) ← placeCard board payer .legs stilettos
  let (s, future) ← placeInHand s payer frightmare
  let (s, attack) ← placeInHand s payer (decoy illusionist)
  let (s, block) ← placeInHand s opponent defender
  let defending ← runActions s (act (.playCard attack) :: passBoth ++ passBoth)
  let popped ← runActions defending ([defend (.defendCard block), defend .defendDone] ++ passBoth)
  let [trigger] := popped.pendingTriggers | none
  let option ← runActions popped [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let settled ← runActions option [act (.pickMay accept)]
  let allowed := settled.setPool payer { actionPoints := 1, resources := 3 }
  return frightmare.wfBool && stilettos.wfBool && !canPlayCard s payer future &&
    canPlayCard allowed payer future == illusionist &&
    !canPlayCard { allowed with illusionistAttackDestroyedByPhantasmThisTurn := [] } payer future &&
    (settled.poolOf payer).actionPoints == (if accept then 1 else 0) &&
    (settled.poolOf payer).resources == (if accept then 0 else 3) &&
    (settled.zone (.player payer .legs)).contains boots == !accept

private def attackingAlly (attacking : Bool) : Option Bool := do
  let (s, _) ← placeCard board payer .legs stilettos
  let (s, source) ← placeCard s payer .permanent ally
  let link : ChainLink := {
    linkId := ⟨20⟩, attacker := payer, defender := opponent,
    attackSource := if attacking then some source else none,
    attackLki := captureLki s source payer }
  let active := { s with combat := some { links := [link], step := .reaction } }
  let (after, events) := destroyObject active source
  let observed := queueArenaDepartures active after events
  return observed.pendingTriggers.length == (if attacking then 1 else 0) &&
    observed.illusionistAttackDestroyedByPhantasmThisTurn.isEmpty

private def representedAlly : Option Bool := do
  let (s, _) ← placeCard board payer .legs stilettos
  let (s, source) ← placeCard s payer .permanent ally
  let lki := captureLki s source payer
  let (s, attack) ← addObject s .combatChain {
    kind := .attackProxy source (some lki), owner := payer, controller := payer, timestamp := ⟨0⟩ }
  let link : ChainLink := {
    linkId := ⟨20⟩, attacker := payer, defender := opponent, attack := some attack,
    attackSource := some source, attackLki := lki }
  let active := { s with combat := some { links := [link], step := .reaction } }
  let (after, events) := destroyByPhantasm active attack
  let observed := queueArenaDepartures active after events
  return events.contains (.destroyed source) && !(events.contains (.destroyed attack)) &&
    observed.pendingTriggers.length == 1 && observed.illusionistAttackDestroyedByPhantasmThisTurn.isEmpty

#guard scenario true true == some true
#guard scenario false false == some true
#guard attackingAlly true == some true
#guard attackingAlly false == some true
#guard representedAlly == some true

end FabTest.PhantasmDestruction
