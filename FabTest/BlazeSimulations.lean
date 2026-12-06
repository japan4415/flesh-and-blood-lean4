module

import FabCards.PRM.HER
import FabTest.CruSimulationFixtures
meta import FabCards.PRM.HER
meta import FabTest.CruSimulationFixtures

/-!
# Tests: Blaze, Firemind stores energy counters on opt and spends X for an arcane action
-/

namespace FabTest.BlazeSimulations

open Fab FabTest.CruSimulationFixtures

private def blaze := FabCards.PRM.HER.HER_117

private def arcaneTwo : CardDef :=
  { id := ⟨"blaze-arcane-two"⟩
    front :=
      { name := "Blaze Arcane Two"
        supertypes := [.class_ .wizard]
        types := [.action]
        cost := some { }
        playEffect := some { body := .prim (.dealDamage .arcane (.seated opponent) (.const 2)) } } }

private def opponentHero : CardDef :=
  { id := ⟨"blaze-opponent-hero"⟩
    front := { name := "Fixture Hero", types := [.hero], life := some 20, intellect := some 4 } }

private def act (player : PlayerId) (kind : ActionKind) : Action := ⟨.player player, kind⟩

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[blaze, arcaneTwo, opponentHero]⟩, active := some payer, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (s.setLife payer 20).setLife opponent 20

/-- Opting with a hero grants one energy counter per card looked at. -/
private def optCounters : Option Bool := do
  let (s, hero) ← placeCard board payer .hero blaze
  let (s, _other) ← placeCard s opponent .hero opponentHero
  let after := recordCombatStatGain s s [.opted payer 1 2]
  let some trigger := after.pendingTriggers.head? | return false
  let running := { after with
    pending := [.run payer hero false [] [trigger.effect], .priority payer 0] }
  let (done, _) ← (advance 64 running []).toOption
  return ((done.obj? hero).map (fun object : Object => object.counterCount .energy)).getD 0 == 3

/-- Spending two energy counters enables banishing an arcane-2 Wizard action. -/
private def spendCounters : Option Bool := do
  let (s, hero) ← placeCard board payer .hero blaze
  let (s, _other) ← placeCard s opponent .hero opponentHero
  let (s, target) ← placeInHand s payer arcaneTwo
  let (s, _) := execPrim s payer ⟨0⟩ [] (.addCounter (.declared hero) .energy (.const 3))
  let activated ← runActions s [act payer (.activateAbility hero 1)]
  let (choosing, _) ← (step 64 activated (act payer (.pickVariableResources (some 2)))).toOption
  let spent := ((choosing.obj? hero).map (fun object : Object => object.counterCount .energy)).getD 0
  let some layer := (choosing.zone .stack).head? | return false
  let (_, _, frames) := execPrim choosing payer layer [] (.banishedCardEffect (.banishHandArcaneX
    { supertypes := [.class_ .wizard] }))
  let offered := frames.any fun frame =>
    match frame with
    | .chooseShuffleCards _ _ candidates _ _ _ => candidates.contains target
    | _ => false
  return spent == 1 && offered

#guard optCounters == some true
#guard spendCounters == some true

end FabTest.BlazeSimulations
