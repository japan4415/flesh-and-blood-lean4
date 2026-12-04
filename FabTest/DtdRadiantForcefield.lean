module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.DtdRadiantForcefield

open Fab FabCards FabTest.CruSimulationFixtures

private def soulCard : CardDef := {
  id := ⟨"Soul fixture"⟩
  front := { name := "Soul fixture", types := [.action] } }

private def board : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[DTD.DTD_081_Y, soulCard]⟩
    active := some payer, turn := 4, phase := .actionPhase
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (state.setLife payer 30).setLife opponent 30

private def damage (state : GameState) (kind : DamageKind) (preventable : Bool) : Option GameState :=
  let effect : Effect := .prim (.dealDamage kind (.seated payer) (.const 3) preventable)
  let pending := Frame.run opponent ⟨0⟩ false [] [effect] ::
    .gameStateProcess :: .flushTriggers :: state.pending
  ((advance 64 { state with pending } []).toOption).map Prod.fst

private def banishCostThenEmptySoulTrigger : Option Bool := do
  let (state, _) ← placeInHand board payer DTD.DTD_081_Y
  let (state, first) ← placeCard state payer .soul soulCard
  let (state, _) ← placeCard state payer .soul soulCard
  let handCard ← (state.zone (.player payer .hand)).head?
  let paid ← runActions state [⟨.player payer, .playCard handCard⟩]
  let inArena ← runActions paid passBoth
  let source ← (inArena.zone (.player payer .permanent)).head?
  let choosing ← damage inArena .physical true
  let _ :: .arcaneDamage _ replacements _ _ _ :: _ := choosing.pending | none
  let choice ← replacements.find? (fun replacement => match replacement.action with
    | .mandatorySoulCardPrevent card _ => card == first
    | _ => false)
  let one ← runActions choosing [⟨.player payer, .pickReplacement (some choice.id)⟩]
  let two ← damage one .arcane false
  let [trigger] := two.pendingTriggers | none
  let (refilled, _) ← placeCard two payer .soul soulCard
  let finished ← resolveSingleTrigger refilled
  return !(legalActions choosing).contains ⟨.player payer, .pickReplacement none⟩ &&
    one.lifeOf payer == 28 && (one.zone (.player payer .soul)).length == 1 &&
    two.lifeOf payer == 25 && (two.zone (.player payer .soul)).isEmpty &&
    (two.zone (.player payer .banished)).length == 2 &&
    trigger.source == source && (two.locate source).isSome &&
    (finished.zone (.player payer .permanent)).isEmpty &&
    (finished.zone (.player payer .graveyard)).length == 1 &&
    (finished.zone (.player payer .soul)).length == 1

#guard banishCostThenEmptySoulTrigger == some true

end FabTest.DtdRadiantForcefield
