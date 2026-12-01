module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.PermanentAttackSourceSimulations

open Fab FabTest.CruSimulationFixtures

private def corpse := FabCards.IAR.IAR_090

private def board : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[corpse]⟩, active := some payer, turn := 8,
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (s.setLife payer 24).setLife opponent 24

private def moveSource (kind : ObjectKind) : Option Bool := do
  let origin := Zone.player payer .permanent
  let (s, source) ← addObject board origin
    { kind, owner := payer, controller := payer, life := corpse.front.life, timestamp := ⟨0⟩ } .top
  let (s, proxy) ← addObject s .stack
    { kind := .attackProxy source (some (captureLki s source payer)), owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let (attacking, attack, events) := enterAttackStep s proxy payer
  let link ← attacking.combat.bind CombatChain.activeLink?
  let (closed, departures) := closeCombatChainStep attacking
  return attacking.locate source == some .combatChain &&
    attacking.locate attack == some .combatChain && link.attackSource == some source &&
    link.attackSourceOrigin == some origin && events.contains (.moved source source origin .combatChain) &&
    closed.locate source == some origin && closed.locate attack == none &&
    departures.contains (.moved source source .combatChain origin) &&
    (closed.obj? source).any (fun obj => obj.kind == kind && obj.life == corpse.front.life)

#guard moveSource (.createdCard corpse.id) == some true
#guard moveSource (.token corpse.id) == some true

end FabTest.PermanentAttackSourceSimulations
