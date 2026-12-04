module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.TemporalWobble

open Fab FabCards FabTest.CruSimulationFixtures

private def wobble := PEN.PEN_112_R

private def spell (cost : Nat) : CardDef :=
  { id := ⟨"Wobble test enemy action"⟩
    front :=
      { name := "Wobble test enemy action", types := [.action]
        cost := some { actionPoints := 1, resources := cost }
        playEffect := some { body := .prim (.gainLife .controller (.const 5)) } } }

private def sigil : CardDef :=
  { id := ⟨"Wobble test Sigil"⟩
    front := { name := "Test Sigil", types := [.token], subtypes := [.aura] } }

private def otherAura : CardDef :=
  { id := ⟨"Wobble test other aura"⟩
    front := { name := "Other Test Aura", types := [.token], subtypes := [.aura] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def scenario (count : Nat) (removeTarget : Bool) : Option Bool := do
  let target := spell 1
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[wobble, target, sigil, otherAura]⟩,
    active := some opponent, turn := 4, phase := .actionPhase, turnOrder := [opponent, payer],
    pending := [.priority opponent 0] }
  let s := ((initial.setLife payer 20).setLife opponent 20).setPool opponent
    { actionPoints := 1, resources := 1 }
  let s := createTokens (createTokens (createTokens s payer sigil.id count) payer otherAura.id 2)
    opponent sigil.id 2
  let (s, hand) ← placeInHand s payer wobble
  let (s, enemy) ← placeInHand s opponent target
  let waiting ← runActions s [other (.playCard enemy), other .pass]
  let [layer] := waiting.zone .stack | none
  let cast := act (.playCard hand)
  if count ≤ 1 then
    return !(legalActions waiting).contains cast
  let aiming ← runActions waiting [cast]
  let stacked ← runActions aiming [act (.pickObjectTarget layer)]
  let response ← if removeTarget then
      (moveRuleObj stacked layer (.player opponent .graveyard)).map Prod.fst
    else some stacked
  let finished ← runActions response passBoth
  return wobble.wfBool && (finished.poolOf opponent).actionPoints == 1 &&
    finished.lifeOf opponent == 20 && !(finished.zone .stack).contains layer &&
    (finished.zone (.player opponent .graveyard)).any (fun id =>
      (finished.cardDefOf? id).any (·.id == target.id))

#guard scenario 1 false == some true
#guard scenario 2 false == some true
#guard scenario 2 true == some true

end FabTest.TemporalWobble
