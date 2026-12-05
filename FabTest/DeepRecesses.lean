module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.DeepRecesses

open Fab FabCards FabTest.CruSimulationFixtures

private def recesses := PEN.PEN_190_B

private def residue (name : String) : CardDef := {
  id := ⟨"Deep Recesses fixture " ++ name⟩
  front := { name, types := [.action] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (accept ownLifeLost : Bool) : Option Bool := do
  let ownCard := residue "Own Graveyard"
  let otherCard := residue "Other Graveyard"
  let base : GameState := {
    config := .ccDuel, cards := ⟨[recesses, ownCard, otherCard]⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((base.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 1 }
  let s := if ownLifeLost then (applyDamageWithPrevention s payer .generic 1).1 else s
  let (s, own) ← placeCard s payer .graveyard ownCard
  let (s, theirs) ← placeCard s opponent .graveyard otherCard
  let (s, strike) ← placeInHand s payer recesses
  let defending ← runActions s (act (.playCard strike) :: passBoth ++ passBoth)
  let between ← runActions defending
    (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth ++ passBoth ++ passBoth)
  let [trigger] := between.pendingTriggers | none
  let choosing ← runActions between [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let selected ← runActions choosing [act (.pickMay accept)]
  let choose (id : ObjId) := [act (.pickShuffleCard (some id)), act (.pickShuffleCard none)]
  let cards ← if !accept then some selected else
    runActions selected ((if ownLifeLost then choose own else []) ++ choose theirs)
  let payerBanished := cards.zone (.player payer .banished)
  let faceDown := payerBanished.any (fun id =>
    (cards.obj? id).any (·.faceDown) && (cards.cardDefOf? id).any (·.id == recesses.id))
  return recesses.wfBool && faceDown == accept && cards.lifeOf opponent == 24 &&
    (cards.zone (.player opponent .banished)).length == (if accept then 1 else 0) &&
    payerBanished.length == (if !accept then 0 else if ownLifeLost then 2 else 1) &&
    (cards.zone (.player payer .graveyard)).contains own == !(accept && ownLifeLost) &&
    (cards.zone (.player opponent .graveyard)).contains theirs == !accept

#guard scenario true true == some true
#guard scenario true false == some true
#guard scenario false true == some true

end FabTest.DeepRecesses
