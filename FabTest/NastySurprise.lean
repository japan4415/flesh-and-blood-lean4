module

import FabCards.HVY
import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.NastySurprise

open Fab FabCards FabTest.CruSimulationFixtures

private def nasty := HVY.HVY_207_B
private def prizes := [HVY.HVY_240, TCC.TCC_105, TCC.TCC_107]
private def filler : CardDef := {
  id := ⟨"Nasty Surprise Filler"⟩, front := { name := "Fixture card", types := [.action] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[nasty, filler] ++ prizes⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩

private def runEffect (s : GameState) (controller : PlayerId) (effect : Effect) : Option GameState :=
  ((advance 64 { s with pending := [
    .run controller ⟨0⟩ false [] [effect], .flushTriggers, .priority payer 0] } []).toOption).map Prod.fst

private def discards (opposing optionalSelection : Bool) : Option Bool := do
  let (s, card) ← placeInHand board payer nasty
  let s ← if optionalSelection then (placeInHand s payer filler).map Prod.fst else some s
  let source := if opposing then opponent else payer
  let offered ← runEffect s source (.prim (.discardChoice (.seated payer) .any (.const 1)))
  let ready ← if optionalSelection then runActions offered [act (.pickDiscardCard card)] else some offered
  let finished ← if opposing then resolveSingleTrigger ready else some ready
  return nasty.wfBool && (ready.zone (.player payer .graveyard)).length == 1 &&
    ready.pendingTriggers.length == (if opposing then 1 else 0) &&
    prizes.all (fun prize => controlledPermanentCount finished payer prize.id == (if opposing then 1 else 0)) &&
    prizes.all (fun prize => controlledPermanentCount finished opponent prize.id == 0)

private def fromDeck : Option Bool := do
  let (s, card) ← placeCard board payer .deck nasty
  let ready ← runEffect s opponent (.prim (.moveCard (.declared card) .graveyard .top false))
  let finished ← resolveSingleTrigger ready
  return prizes.all (fun prize => controlledPermanentCount finished payer prize.id == 1)

private def normalChainClear : Option Bool := do
  let (s, card) ← placeInHand board payer nasty
  let attacking ← runActions s (act (.playCard card) :: passBoth ++ passBoth)
  let finish := finishCombatClose attacking []
  return finish.1.pendingTriggers.isEmpty && finish.1.combat.isNone &&
    (finish.1.zone (.player payer .graveyard)).length == 1

#guard [true, false].all fun opposing => [true, false].all fun selection => discards opposing selection == some true
#guard fromDeck == some true
#guard normalChainClear == some true

end FabTest.NastySurprise
