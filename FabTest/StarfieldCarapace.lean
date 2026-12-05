module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.StarfieldCarapace

open Fab FabCards FabTest.CruSimulationFixtures

private def carapace := OMN.OMN_249
private def aphrodias := OMN.OMN_003
private def hero : CardDef := {
  id := ⟨"Carapace Hero"⟩, front := {
    name := "Fixture Hero", types := [.hero], life := some 30, intellect := some 4 } }
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def carapaceOutcome (opposing : Bool) : Option Bool := do
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[carapace, aphrodias, OMN.OMN_203, hero]⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0]
    holoAuraEnteredThisTurn := [payer] }
  let s := (setup.setLife payer 30).setLife opponent 30
  let (s, own) ← placeCard s payer .hero hero
  let (s, other) ← placeCard s opponent .hero hero
  let (s, weapon) ← placeCard s payer .weapon aphrodias
  let (s, equipment) ← placeCard s payer .chest carapace
  let activate := act (.activateAbility weapon 0 (some (if opposing then other else own)))
  let ready ← runActions s (act (.activateAbility equipment 0) :: passBoth)
  let hit ← runActions ready (activate :: passBoth)
  let done ← if opposing then resolveSingleTrigger hit else some hit
  return carapace.wfBool && !(legalActions s).contains activate && (legalActions ready).contains activate &&
    (ready.zone (.player payer .chest)).isEmpty && (ready.poolOf payer).resources == 0 &&
    (done.zone (.player payer .permanent)).length == (if opposing then 1 else 0) &&
    (done.lifeOf opponent, done.lifeOf payer) == (if opposing then (28, 30) else (30, 28))

#guard carapaceOutcome true == some true
#guard carapaceOutcome false == some true

end FabTest.StarfieldCarapace
