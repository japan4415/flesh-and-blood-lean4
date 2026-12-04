module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.PermanentInterment

open Fab FabCards FabTest.CruSimulationFixtures

private def corpse : CardDef := {
  id := ⟨"Permanent Interment Shadow fixture"⟩
  front := { name := "Fixture Shadow", types := [.action], supertypes := [.talent .shadow], pitch := some 3 } }

private def unrelated : CardDef := {
  id := ⟨"Permanent Interment ineligible fixture"⟩, front := { name := "Fixture Other", types := [.action] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def choose (index : Nat) : Action := act (.pickMode index)

private def scenario (card : CardDef) (payment : Nat) (pitch two : Bool) : Option Bool := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, corpse, unrelated]⟩, active := some payer
    turn := 3, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer
    { actionPoints := 1, resources := if pitch then 0 else 3 }
  let (s, source) ← placeInHand s payer card
  let (s, first) ← placeCard s payer .banished corpse
  let (s, second) ← placeCard s payer .banished (if two then corpse else unrelated)
  let (s, enemy) ← placeCard s opponent .banished corpse
  let (s, paymentCard) ← if pitch then placeInHand s payer corpse else some (s, ⟨0⟩)
  let attacked ← runActions s (act (.playCard source) :: passBoth)
  let choosing ← resolveSingleTrigger attacked
  let modes := legalActions choosing
  let paid ← runActions choosing ([choose payment] ++ (if pitch && payment > 0 then [act (.pitchCard paymentCard)] else []))
  let resolved ← if two && payment > 0 then runActions paid [choose 1] else some paid
  let link ← resolved.combat.bind CombatChain.activeLink?
  let count := min payment (if two then 2 else 1)
  return card.wfBool && modes.contains (choose payment) && !(modes.contains (choose 4)) &&
    (resolved.obj? first).any (·.faceDown == (payment > 0)) &&
    (resolved.obj? second).any (·.faceDown == (two && payment > 1)) &&
    (resolved.obj? enemy).any (!·.faceDown) && link.powerBonus == Int.ofNat count &&
    (resolved.poolOf payer).resources == 3 - payment

#guard scenario IAR.IAR_191_R 0 false true == some true
#guard scenario IAR.IAR_192_Y 1 false true == some true
#guard scenario IAR.IAR_193_B 2 true true == some true
#guard scenario IAR.IAR_193_B 3 false false == some true

end FabTest.PermanentInterment
