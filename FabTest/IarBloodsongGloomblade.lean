module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.IarBloodsongGloomblade

open Fab FabTest.CruSimulationFixtures

private def aura : CardDef := {
  id := ⟨"Bloodsong test Aura"⟩
  front := { name := "Bloodsong test Aura", types := [.action], subtypes := [.aura] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def banishAura (take : Bool) : Option Bool := do
  let attack := FabCards.IAR.IAR_114_R
  let state : GameState := {
    config := .ccDuel, cards := ⟨[attack, aura]⟩, active := some payer, turn := 8,
    turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let s := ((state.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, spell) ← placeCard s payer .banished attack
  let (s, own) ← placeCard s payer .permanent aura
  let (s, theirAura) ← placeCard s opponent .permanent aura
  let attacking ← runActions s (act (.playCard spell) :: passBoth ++ passBoth)
  let hit ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let [trigger] := hit.pendingTriggers | none
  let choices ← runActions hit [act (.pickTriggerStart payer)]
  let offered := legalActions choices
  let takeAura := act (.pickTrigger trigger.id none (some theirAura))
  let decline := act (.pickTrigger trigger.id)
  let completed ← runActions choices ((if take then takeAura else decline) :: passBoth)
  return attack.wfBool && offered.contains takeAura && offered.contains decline &&
    !(offered.contains (act (.pickTrigger trigger.id none (some own)))) &&
    (completed.locate theirAura).isNone == take &&
    (completed.zone (.player opponent .banished)).length == (if take then 1 else 0) &&
    completed.locate own == some (.player payer .permanent)

#guard banishAura true == some true
#guard banishAura false == some true

end FabTest.IarBloodsongGloomblade
