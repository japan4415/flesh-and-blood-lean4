module

import FabCards.ARD.AHA
import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.ARD.AHA
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

/-!
# Tests: Reverent Rerebrace sharpens a Zenith Blade an additional time
-/

namespace FabTest.ReverentRerebraceSimulations

open Fab FabTest.CruSimulationFixtures

private def rerebrace := FabCards.ARD.AHA.AHA_005
private def zenithBlade := FabCards.MPW.MPW_005

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[rerebrace, zenithBlade]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 9, actionPoints := 2 }

private def sharpenScenario (withRerebrace : Bool) : Option (Nat × Bool) := do
  let (s, blade) ← placeCard board payer .weapon zenithBlade
  let (s, arms) ← if withRerebrace then
      (placeCard s payer .arms rerebrace).map (fun (st, id) => (st, some id))
    else some (s, none)
  let (st, _, frames) := execPrim s payer ⟨0⟩ [] (.sharpen (.declared blade))
  let started ← (advance 64 { st with pending := frames ++ st.pending } []).toOption.map Prod.fst
  let afterPay ← match arms with
    | some _ => runActions started [⟨.player payer, .pickMay true⟩]
    | none => some started
  let (done, _) ← (advance 64 afterPay []).toOption
  let counters := ((done.obj? blade).map (fun o : Object => o.counterCount .plusOnePower)).getD 0
  let destroyed := match arms with
    | some id => !(done.zone (.player payer .arms)).contains id
    | none => true
  return (counters, destroyed)

#guard sharpenScenario true == some (2, true)
#guard sharpenScenario false == some (1, true)

end FabTest.ReverentRerebraceSimulations
