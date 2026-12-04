module

import FabCards.ROS
import FabCards.ELE
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabCards.ELE
meta import FabTest.CruSimulationFixtures

namespace FabTest.EarthsEmbrace

open Fab FabCards FabTest.CruSimulationFixtures

private def embrace := ROS.ROS_034_B
private def embodiment := ELE.ELE_109

private def earthCard : CardDef := {
  id := ⟨"Earth's Embrace banishment fixture"⟩
  front := { name := "Earth Fixture", types := [.action], supertypes := [.talent .earth] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[embrace, embodiment, earthCard]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  (s.setLife payer 30).setLife opponent 30

private def scenario (banisher ending : PlayerId) (faceDown denyTokens : Bool) : Option Bool := do
  let (s, source) ← placeCard board payer .permanent embrace
  let (s, card) ← placeCard s opponent .hand earthCard
  let effect : Effect := .prim (.banish (.declared card) faceDown)
  let (observed, _) ← (advance 64 {
    s with pending := [.run banisher source false [] [effect], .priority payer 0] } []).toOption
  let [removed] := observed.zone (.player opponent .banished) | none
  let (reset, _) ← moveObj observed removed (.player opponent .graveyard)
  let forbid : ContinuousEffect := {
    id := reset.nextTimestamp, source, controller := payer, target := .player payer
    op := .cantCreateTokenSubtype .aura, timestamp := ⟨reset.nextTimestamp⟩ }
  let prepared := if denyTokens then { reset with activeEffects := forbid :: reset.activeEffects } else reset
  let (started, _) ← (advance 64 { prepared with active := some ending, pending := [.endPhaseStart ending] } []).toOption
  let ready ← if ending == payer then do
    let [trigger] := started.pendingTriggers | none
    runActions started [⟨.player ending, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
    else some started
  let arena := ready.zone (.player payer .permanent)
  let kept := ending != payer || (banisher == payer && !faceDown)
  let token := arena.any fun id => (ready.cardDefOf? id).any (·.id == embodiment.id)
  return embrace.wfBool && arena.contains source == kept && token == (ending == payer && !denyTokens)

#guard scenario payer payer false false == some true
#guard scenario opponent payer false false == some true
#guard scenario payer payer true false == some true
#guard scenario opponent payer false true == some true
#guard scenario opponent opponent false false == some true

end FabTest.EarthsEmbrace
