module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.FlailOfAgony

open Fab FabCards FabTest.CruSimulationFixtures

private def blocker : CardDef :=
  { id := ⟨"Flail Fixture Blocker"⟩, front :=
    { name := "Fixture Blocker", types := [.action], defense := some 1 } }

private def board (life : Int) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[DTD.DTD_135, ARC.ARC_112, blocker]⟩, active := some payer
    turn := 3, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer life).setLife opponent 30).setPool payer { actionPoints := 2 }

private def lethal : Option Bool := do
  let (s, flail) ← placeCard (board 1) payer .weapon DTD.DTD_135
  let action : Action := ⟨.player payer, .attackWeapon flail⟩
  let (finished, events) ← (step 64 s action).toOption
  return DTD.DTD_135.wfBool && (legalActions s).contains action &&
    !(legalActions (s.setLife payer 0)).contains action && events.contains (.lifeLost payer 1) &&
    finished.lifeOf payer == 0 && finished.lifeOf opponent == 30 &&
    finished.result == some (.won [opponent]) && finished.combat.isNone &&
    (finished.zone (.player payer .permanent)).isEmpty

private def attack (blocked : Bool) : Option Bool := do
  let (s, flail) ← placeCard (board 10) payer .weapon DTD.DTD_135
  let (s, defend) ← placeInHand s opponent blocker
  let action : Action := ⟨.player payer, .attackWeapon flail⟩
  let (paid, events) ← (step 64 s action).toOption
  let attacking ← runActions paid (passBoth ++ passBoth)
  let declarations := if blocked then [⟨.player opponent, .defendCard defend⟩] else []
  let waiting ← runActions attacking (declarations ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let settled ← if blocked then some waiting else resolveSingleTrigger waiting
  let final ← runActions settled passBoth
  return events.contains (.lifeLost payer 1) && paid.lifeLostThisTurn.contains payer &&
    final.lifeOf payer == 9 && final.lifeOf opponent == (if blocked then 30 else 29) &&
    (final.zone (.player payer .permanent)).length == (if blocked then 0 else 1) &&
    (final.poolOf payer).actionPoints == 1 &&
    !(legalActions final).contains action

#guard lethal == some true
#guard attack false == some true
#guard attack true == some true

end FabTest.FlailOfAgony
