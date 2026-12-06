module

import FabCards.ARD.AHA
import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.ARD.AHA
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

/-!
# Tests: Polished Blade spends +1 power counters on an attacking sword for extra modes
-/

namespace FabTest.PolishedBladeSimulations

open Fab FabTest.CruSimulationFixtures

private def polished := FabCards.ARD.AHA.AHA_009_R
private def zenithBlade := FabCards.MPW.MPW_005

private def act (player : PlayerId) (kind : ActionKind) : Action := ⟨.player player, kind⟩

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[polished, zenithBlade]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 20, actionPoints := 3 }

/-- Attack with a two-counter sword and spend one counter for two modes. -/
private def scenario : Option Bool := do
  let (s, sword) ← placeCard board payer .weapon zenithBlade
  let (s, reaction) ← placeInHand s payer polished
  let (s, _) := execPrim s payer ⟨0⟩ [] (.addCounter (.declared sword) .plusOnePower (.const 2))
  let ready ← runActions s ([act payer (.attackWeapon sword)] ++ passBoth ++ passBoth ++
    [act opponent .defendDone] ++ passBoth)
  let some attack := (ready.combat.bind CombatChain.activeLink?).bind (·.attack) | none
  let announcing ← runActions ready [act payer (.playCard reaction)]
  let (choosing, _) ← (step 64 announcing (act payer (.pickVariableResources (some 1)))).toOption
  let (firstMode, _) ← (step 64 choosing (act payer (.pickMode 0))).toOption
  let (secondMode, _) ← (step 64 firstMode (act payer (.pickMode 2))).toOption
  let (targeted, _) ← (step 64 secondMode (act payer (.pickObjectTarget attack))).toOption
  let done ← runActions targeted (passBoth ++ passBoth)
  let counters := ((done.obj? sword).map (fun object : Object => object.counterCount .plusOnePower)).getD 0
  return counters == 1 && done.lifeOf opponent == 26

#guard scenario == some true

end FabTest.PolishedBladeSimulations
