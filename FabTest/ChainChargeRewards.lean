module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.ChainChargeRewards

open Fab FabCards FabTest.CruSimulationFixtures

private def strike (color : ColorStrip) : CardDef := {
  id := ⟨if color == .yellow then "Chain Charge Yellow fixture" else "Chain Charge Red fixture"⟩
  front := {
    name := "Fixture Strike", types := [.action], subtypes := [.attack], power := some 3
    color := some color, cost := some { actionPoints := 1 } } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[DTD.DTD_051_R, DTD.DTD_052_R, DTD.DTD_232, strike .yellow, strike .red]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def hit (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)

private def openCharged (s : GameState) (card : ObjId) (charge : Option ObjId) : Option GameState :=
  let payment := [act (.pickMay charge.isSome)] ++ charge.toList.map (fun id => act (.pickHandCostCard id))
  runActions s (act (.playCard card) :: payment ++ passBoth ++ passBoth)

private def spirit (color : Option ColorStrip) : Option Bool := do
  let (s, cast) ← placeInHand board payer DTD.DTD_052_R
  let (s, fuel) ← placeInHand s payer (strike (color.getD .red))
  let (s, later) ← placeInHand s payer (strike .red)
  let opened ← openCharged s cast (color.map fun _ => fuel)
  let first ← hit opened
  let qualifies := color == some .yellow
  let firstReward ← if qualifies then resolveSingleTrigger first else some first
  let ready ← runActions firstReward passBoth
  let announced ← runActions ready [act (.playCard later)]
  let afterCourage ← if qualifies then resolveSingleTrigger announced else some announced
  let next ← runActions afterCourage (passBoth ++ passBoth)
  let second ← hit next
  let secondReward ← if qualifies then resolveSingleTrigger second else some second
  let closed := (closeCombatChainStep secondReward).1
  return DTD.DTD_052_R.wfBool && first.pendingTriggers.length == (if qualifies then 1 else 0) &&
    second.pendingTriggers.length == (if qualifies then 1 else 0) &&
    controlledPermanentCount firstReward payer DTD.DTD_232.id == (if qualifies then 1 else 0) &&
    controlledPermanentCount afterCourage payer DTD.DTD_232.id == 0 &&
    controlledPermanentCount secondReward payer DTD.DTD_232.id == (if qualifies then 1 else 0) &&
    !(closed.delayedTriggers.any (·.watch == .attackActionHitsThisChain))

private def beckoning : Option Bool := do
  let (s, recovered) ← placeCard board payer .graveyard (strike .red)
  let (s, fuel) ← placeInHand s payer (strike .yellow)
  let (s, cast) ← placeInHand s payer DTD.DTD_051_R
  let opened ← openCharged s cast (some fuel)
  let struck ← hit opened
  let choice ← resolveSingleTrigger struck
  let pick := act (.pickShuffleCard (some recovered))
  let result ← runActions choice [pick, act (.pickShuffleCard none)]
  let top ← (result.zone (.player payer .deck)).head?
  return DTD.DTD_051_R.wfBool && (legalActions choice).contains pick &&
    (result.cardDefOf? top).any (·.id == (strike .red).id)

#guard [none, some .red, some .yellow].all fun color => spirit color == some true
#guard beckoning == some true

end FabTest.ChainChargeRewards
