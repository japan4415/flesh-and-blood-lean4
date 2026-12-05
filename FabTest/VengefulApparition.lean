module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.VengefulApparition

open Fab FabCards.MST FabTest.CruSimulationFixtures

private def aura (cost : Nat) : CardDef :=
  { id := ⟨"Apparition aura " ++ toString cost⟩, front :=
    { name := "Fixture Aura", types := [.action], subtypes := [.aura],
      cost := some { actionPoints := 1, resources := cost } } }

private def action (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def release (apparition : CardDef) (cost : Nat) (keepIllusionistAura instant : Bool) : Option Bool := do
  let subject := aura cost
  let above := match apparition.front.color with
    | some .red => 3
    | some .yellow => 2
    | _ => 1
  let expensive := aura above
  let s : GameState := {
    config := .ccDuel, cards := ⟨[apparition, subject, expensive]⟩, active := some payer
    phase := .actionPhase, turn := 4, turnOrder := [payer, opponent] }
  let s := ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := above, actionPoints := 1 }
  let (s, current) ← placeCard s payer .permanent apparition
  let s ← if keepIllusionistAura then (placeCard s payer .permanent apparition).map Prod.fst else some s
  let (s, cheap) ← placeInHand s payer subject
  let (s, aboveLimit) ← placeInHand s payer expensive
  let destroy := Frame.run opponent current false [] [.prim (.destroy .self_)]
  let (triggered, _) ← (advance 64 { s with pending := [destroy, .flushTriggers, .priority payer 0] } []).toOption
  let ready ← resolveSingleTrigger triggered
  let legal := legalActions ready
  let cast := action (.playCard cheap instant)
  let permission := action (.playCard cheap true)
  if keepIllusionistAura then
    return !legal.contains permission
  else
    let after ← runActions ready (cast :: passBoth)
    let installed ← (after.zone (.player payer .permanent)).find? fun id =>
      (after.cardDefOf? id).any (·.id == subject.id)
    return legal.contains permission && !legal.contains (action (.playCard aboveLimit true)) &&
      (after.obj? installed).any (fun o => o.plusPowerCounters == (if instant then 1 else 0)) &&
      (after.poolOf payer).actionPoints == (if instant then 1 else 0) &&
      !(after.activeEffects.any fun effect =>
        match effect.op with
        | .nextCardAsInstantWithEntryCounter _ _ => true
        | _ => false)

private def defendedAura : Option Bool := do
  let strike : CardDef :=
    { id := ⟨"Apparition defense fixture"⟩, front :=
      { name := "Fixture Attack", types := [.action], subtypes := [.attack],
        power := some 3, cost := some { actionPoints := 1 } } }
  let base : GameState := {
    config := .ccDuel, cards := ⟨[MST_155_R, strike]⟩, active := some payer
    phase := .actionPhase, turn := 4, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((base.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }
  let (s, strikeId) ← placeInHand s payer strike
  let (s, defending) ← placeInHand s opponent MST_155_R
  let attacked ← runActions s (action (.playCard strikeId) :: passBoth ++ passBoth)
  let blocked ← runActions attacked [⟨.player opponent, .defendCard defending⟩, ⟨.player opponent, .defendDone⟩]
  let closed := (finishCombatClose blocked []).1
  return closed.pendingTriggers.isEmpty &&
    (closed.faceUpGraveyardContents opponent).any fun id => (closed.cardDefOf? id).any (·.id == MST_155_R.id)

#guard defendedAura == some true
#guard MST_155_R.wfBool && MST_156_Y.wfBool && MST_157_B.wfBool
#guard release MST_155_R 2 false true == some true
#guard release MST_156_Y 1 false true == some true
#guard release MST_157_B 0 false true == some true
#guard release MST_155_R 0 false false == some true
#guard release MST_155_R 2 true true == some true

end FabTest.VengefulApparition
