module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.GravenGaslight

open Fab FabCards FabTest.CruSimulationFixtures

private def gaslight := PEN.PEN_136
private def silver := EVR.EVR_195
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def resolveTwice : Option Bool := do
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[gaslight, silver]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let initial := (setup.setLife payer 20).setLife opponent 20
  let (s, source) ← placeCard initial payer .graveyard gaslight
  let (s, unrelated) ← placeCard s payer .graveyard gaslight
  let ready := createTokens s payer silver.id 4
  let [first, second, third, fourth] := ready.zone (.player payer .permanent) | none
  let ability := act (.activateAbility source 0)
  let pick (id : ObjId) := act (.pickObjectTarget id)
  let waiting ← runActions ready [ability, pick first, pick second, ability, pick third, pick fourth]
  let done ← runActions waiting (passBoth ++ passBoth)
  let [equipped] := done.zone (.player payer .weapon) | none
  return gaslight.wfBool && !(legalActions s).contains ability &&
    (waiting.zone .stack).length == 2 && (waiting.zone (.player payer .permanent)).isEmpty &&
    done.zone (.player payer .graveyard) == [unrelated] &&
    (done.cardDefOf? equipped).any (fun card => card.id == gaslight.id) &&
    !(spellvoidEffects done payer).isEmpty &&
    !(legalActions done).contains (act (.activateAbility equipped 0))

#guard resolveTwice == some true

end FabTest.GravenGaslight
