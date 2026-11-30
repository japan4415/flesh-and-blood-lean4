module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.AllyDeathSimulations

open Fab FabTest.CruSimulationFixtures

private def templar := FabCards.IAR.IAR_059_R
private def outlaw := FabCards.IAR.IAR_086_R
private def corpse := FabCards.IAR.IAR_090
private def gate := FabCards.IAR.IAR_222

private def board : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[templar, outlaw, corpse, gate]⟩, active := some payer,
      turn := 8, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (s.setLife payer 24).setLife opponent 24

private def resolveDeaths (byLife : Bool) : Option Bool := do
  let (s, witness) ← placeCard board payer .permanent templar
  let (s, dead) ← placeCard s payer .permanent outlaw
  let (s, rival) ← placeCard s opponent .permanent outlaw
  let staged := if byLife then
    { updateSingleObject s dead (fun ally => { ally with life := some 0 }) with
      pending := [.gameStateProcess, .priority payer 0] }
  else { s with pending :=
    [.run payer witness false [] [.prim (.destroy (.declared dead))], .flushTriggers, .priority payer 0] }
  let (waiting, _) ← (advance 64 staged []).toOption
  let triggers := waiting.pendingTriggers
  let legal := legalActions waiting
  let ordered ← runActions waiting (⟨.player payer, .pickTriggerStart payer⟩ ::
    triggers.map (fun t => ⟨.player payer, .pickTrigger t.id⟩))
  let finished ← runActions ordered (passBoth ++ passBoth)
  let [produced] := finished.zone (.player payer .banished) | none
  return triggers.length == 2 && triggers.any (·.source == witness) && triggers.any (·.source == dead) &&
    legal.contains ⟨.player payer, .pickTriggerStart payer⟩ &&
    (finished.obj? produced).any (·.kind == .createdCard corpse.id) &&
    controlledPermanentCount finished payer gate.id == 1 &&
    (finished.locate dead).isNone && finished.locate rival == some (.player opponent .permanent) &&
    (finished.zone (.player payer .graveyard)).length == 1

#guard [true, false].all fun byLife => resolveDeaths byLife == some true

private def incarnateVanishes : Option Bool := do
  let changed := { corpse with front := { corpse.front with
    keywords := .decay :: corpse.front.keywords
    abilities := outlaw.front.abilities } }
  let seeded := { board with cards := ⟨[templar, outlaw, changed, gate]⟩ }
  let (s, witness) ← placeCard seeded payer .permanent templar
  let (s, incarnation) ← addObject s (.player payer .permanent)
    { kind := .createdCard changed.id, owner := payer, controller := payer,
      timestamp := ⟨s.nextTimestamp⟩, life := changed.front.life } .top
  let effect := Effect.prim (.destroy (.declared incarnation))
  let staged := { s with pending :=
    [.run payer witness false [] [effect], .gameStateProcess, .priority payer 0] }
  let (finished, _) ← (advance 64 staged []).toOption
  return finished.pendingTriggers.isEmpty && (finished.locate incarnation).isNone &&
    (finished.zone (.player payer .graveyard)).isEmpty &&
    (finished.zone (.player payer .outside)).isEmpty

#guard incarnateVanishes == some true

end FabTest.AllyDeathSimulations
