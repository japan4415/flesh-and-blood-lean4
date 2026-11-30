module

import FabCards.ThroughHvy
import FabTest.CruSimulationFixtures
meta import FabCards.ThroughHvy
meta import FabTest.CruSimulationFixtures

namespace FabTest.HvyOpeningSimulations

open Fab FabTest.CruSimulationFixtures

private def board : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := FabCards.throughHvyDB, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { resources := 5, actionPoints := 2 }

private def tokens (state : GameState) (player : PlayerId) : List CardId :=
  (state.zone (.player player .permanent)).filterMap (fun id => (state.cardDefOf? id).map (·.id))

-- The action creates both tokens and returns its action point.
private def drink (id first second : CardId) : Option Bool := do
  let card ← FabCards.throughHvyDB.find? id
  let (ready, source) ← placeInHand board payer card
  let after ← runActions ready (⟨.player payer, .playCard source⟩ :: passBoth)
  return (tokens after payer).length == 2 && (tokens after payer).contains first &&
    (tokens after payer).contains second && (tokens after opponent).isEmpty &&
    (after.poolOf payer).actionPoints == (ready.poolOf payer).actionPoints

#guard drink ⟨"HVY_044_B"⟩ ⟨"HVY_240"⟩ ⟨"TCC_105"⟩ == some true
#guard drink ⟨"HVY_089_B"⟩ ⟨"TCC_105"⟩ ⟨"TCC_107"⟩ == some true
#guard drink ⟨"HVY_133_B"⟩ ⟨"HVY_240"⟩ ⟨"TCC_107"⟩ == some true

-- Performance Bonus gets Go Again from arsenal and creates Gold on hits from either zone.
private def performance (id : CardId) (arsenal : Bool) : Option Bool := do
  let card ← FabCards.throughHvyDB.find? id
  let area : ZoneKind := if arsenal then .arsenal else .hand
  let (ready, source) ← placeCard board payer area card
  let defending ← runActions ready (⟨.player payer, .playCard source⟩ :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let [trigger] ← some hit.pendingTriggers | none
  let chosen ← runActions hit [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  let finished ← runActions chosen (passBoth ++ passBoth)
  return linkHasKeyword defending link .goAgain == arsenal && tokens finished payer == [⟨"DYN_243"⟩] &&
    (finished.poolOf payer).actionPoints == (if arsenal then 2 else 1)

#guard [⟨"HVY_225_R"⟩, ⟨"HVY_226_Y"⟩, ⟨"HVY_227_B"⟩].all fun id =>
  [true, false].all fun arsenal => performance id arsenal == some true

end FabTest.HvyOpeningSimulations
