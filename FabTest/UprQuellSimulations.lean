module

import FabCards.ThroughUpr
import FabTest.CruSimulationFixtures
meta import FabCards.ThroughUpr
meta import FabTest.CruSimulationFixtures

namespace FabTest.UprQuellSimulations

open Fab FabTest.CruSimulationFixtures

private def quell (id : CardId) (zone : ZoneKind) (kind : DamageKind) (accept pitch : Bool) : Option Bool := do
  let equipment ← FabCards.throughUprDB.find? id
  let pitchable : CardDef :=
    { id := ⟨"test-quell-resource-card"⟩
      front := { name := "Test card pitched for Quell", types := [.resource], pitch := some 1 } }
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[equipment, pitchable]⟩, turn := 3, active := some opponent
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority opponent 0] }
  let start := ((initial.setLife payer 30).setLife opponent 30).setPool payer
    { resources := if pitch then 0 else 1 }
  let (worn, source) ← placeCard start payer zone equipment
  let (ready, asset) ← placeInHand worn payer pitchable
  let effect := Effect.prim (.dealDamage kind (.seated payer) (.const 3))
  let schedule := Frame.run opponent ⟨0⟩ false [] [effect]
  let (offered, _) ← (advance 96 { ready with pending := schedule :: ready.pending } []).toOption
  let (.chooseReplacement target _ [choice] true :: _) ← some offered.pending | none
  let chosen ← runActions offered [⟨.player payer, .pickReplacement (if accept then some choice else none)⟩]
  let settled ← if accept && pitch then runActions chosen [⟨.player payer, .pitchCard asset⟩] else some chosen
  let (endPhase, _) ← (advance 96 { settled with pending := [.endPhaseStart opponent] } []).toOption
  let destroyed ← if accept then do
    let [trigger] ← some endPhase.pendingTriggers | none
    runActions endPhase [⟨.player opponent, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
    else some endPhase
  return target == payer && ready.lifeOf payer == 30 && offered.lifeOf payer == 30 &&
    settled.lifeOf payer == (if accept then 28 else 27) && settled.locate source == some (.player payer zone) &&
    (settled.poolOf payer).resources == (if !accept && !pitch then 1 else 0) &&
    (settled.zone (.player payer .pitch)).length == (if accept && pitch then 1 else 0) &&
    settled.delayedTriggers.length == (if accept then 1 else 0) &&
    (destroyed.locate source).isNone == accept && destroyed.delayedTriggers.isEmpty

#guard [(⟨"UPR_184"⟩, .chest), (⟨"UPR_185"⟩, .arms), (⟨"UPR_186"⟩, .legs)].all fun (id, zone) =>
  [.physical, .arcane, .generic].all fun kind =>
    [true, false].all fun accept => [true, false].all fun pitch => quell id zone kind accept pitch == some true

end FabTest.UprQuellSimulations
