module

import FabCards.ARD.AST
import FabTest.CruSimulationFixtures
meta import FabCards.ARD.AST
meta import FabTest.CruSimulationFixtures

/-!
# Tests: Cap of Quick Thinking discards an instant to prevent damage and draw
-/

namespace FabTest.CapOfQuickThinkingSimulations

open Fab FabTest.CruSimulationFixtures

private def cap := FabCards.ARD.AST.AST_003

private def instantCard : CardDef :=
  { id := ⟨"cap-instant"⟩
    front := { name := "Cap instant", types := [.instant], cost := some {} } }

private def filler : CardDef :=
  { id := ⟨"cap-filler"⟩
    front := { name := "Cap filler", types := [.action], cost := some {} } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[cap, instantCard, filler]⟩, active := some opponent, turn := 4,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority opponent 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 9, actionPoints := 1 }
    |>.setPool opponent { resources := 9, actionPoints := 1 }

/-- Deal one physical damage from an opponent-controlled source. -/
private def damageFromOpponent (state : GameState) (source : ObjId) : Option GameState :=
  let effect := Effect.prim (.dealDamage .physical (.seated payer) (.const 1))
  let staged := { state with pending := [.run opponent source false [] [effect]] }
  ((advance 64 staged []).toOption).map Prod.fst

private def scenario : Option Bool := do
  let (s, capId) ← placeCard board payer .head cap
  let (s, inst) ← placeInHand s payer instantCard
  let (s, _drawn) ← placeCard s payer .deck filler
  let (s, source) ← placeCard s opponent .weapon filler
  let (installed, _) := execPrim s payer capId []
    (.equipmentOperation (.installDiscardInstantPrevention 1))
  let some effect := installed.activeReplacements.find? (fun (e : ReplacementEffect) =>
    match e.action with
    | .discardInstantPrevent .. => true
    | _ => false) | none
  let offered ← damageFromOpponent installed source
  let resolved ← runActions offered [⟨.player payer, .pickReplacement (some effect.id)⟩]
  let (done, _) ← (advance 64 resolved []).toOption
  let hand := done.zone (.player payer .hand)
  return done.lifeOf payer == 30 && hand.length == 1 && !hand.contains inst &&
    (done.zone (.player payer .graveyard)).length == 1

#guard scenario == some true#guard scenario == some true

end FabTest.CapOfQuickThinkingSimulations
