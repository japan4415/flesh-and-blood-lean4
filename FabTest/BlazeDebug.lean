module

import FabCards.PRM.HER
import FabTest.CruSimulationFixtures
meta import FabCards.PRM.HER
meta import FabTest.CruSimulationFixtures

open Fab FabTest.CruSimulationFixtures

namespace FabTest.BlazeDebug

private def blaze := FabCards.PRM.HER.HER_117

private def act (player : PlayerId) (kind : ActionKind) : Action := ⟨.player player, kind⟩

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[blaze]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (s.setLife payer 20).setLife opponent 20

#eval do
  let (s, hero) ← placeCard board payer .hero blaze
  let (s, _) := execPrim s payer ⟨0⟩ [] (.addCounter (.declared hero) .energy (.const 3))
  let acts := (legalActions s).filter fun (a : Action) => match a.kind with
    | ActionKind.activateAbility _ _ _ _ => true | _ => false
  let s2 := runActions s [act payer (.activateAbility hero 1)]
  pure ((acts.map (fun (a : Action) => (match a.kind with
      | ActionKind.activateAbility id idx _ _ => (id.n, idx) | _ => (0, 0)))),
    s2.isSome, s2.map (fun (st : GameState) => toString (repr st.pending)),
    (blaze.front.abilities.length))

end FabTest.BlazeDebug
