module

import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.JudgeJuryExecutioner

open Fab FabCards.HVY FabTest.CruSimulationFixtures

private def handCard : CardDef :=
  { id := ⟨"Judge Jury Executioner fixture"⟩, front :=
    { name := "Hand Card", types := [.action], defense := some 3 } }

private def bow : CardDef :=
  { id := ⟨"Judge Jury Executioner bow fixture"⟩, front :=
    { name := "Fixture Bow", types := [.weapon], subtypes := [.bow, .twoHanded] } }

private def act (p : PlayerId) (kind : ActionKind) : Action := ⟨.player p, kind⟩

private def arrowHit (aim : Bool) (handSize : Nat) : Option Bool := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[HVY_249_R, handCard, bow]⟩, active := some payer
    turn := 3, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 1 }
  let (s, _) ← placeCard s payer .weapon bow
  let (s, arrow) ← placeCard s payer .arsenal HVY_249_R
  let s := if aim then updateSingleObject s arrow (·.addCounterVal .aim 1) else s
  let (s, _) ← placeInHand s payer handCard
  let s ← (List.range handSize).foldlM (fun state _ => (placeInHand state opponent handCard).map Prod.fst) s
  let originalHand := s.zone (.player opponent .hand)
  let attacked ← runActions s ([act payer (.playCard arrow)] ++ passBoth ++ passBoth)
  let damage ← runActions attacked ([act opponent .defendDone] ++ passBoth ++ passBoth)
  let result ← if aim then resolveSingleTrigger damage else some damage
  let finished ← if aim && handSize > 1 then
      runActions result ((originalHand.take (handSize - 1)).map fun id => act opponent (.pickDiscardCard id))
    else some result
  return damage.lifeOf opponent == 15 &&
    (damage.pendingTriggers.length == 1) == aim &&
    (finished.zone (.player opponent .hand)).length == (if aim then min 1 handSize else handSize) &&
    (finished.zone (.player payer .hand)).length == 1 &&
    (!aim || handSize ≤ 1 || finished.zone (.player opponent .hand) == originalHand.drop (handSize - 1))

#guard HVY_249_R.wfBool
#guard arrowHit true 3 == some true
#guard arrowHit true 1 == some true
#guard arrowHit true 0 == some true
#guard arrowHit false 3 == some true

end FabTest.JudgeJuryExecutioner
