module

import FabCards.ELE
import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.ELE
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.ArsenalSweepSimulations

open Fab FabTest.CruSimulationFixtures

private def card := FabCards.IAR.IAR_164_R
private def ordinary := FabCards.WTR.WTR_203_R
private def reaction := FabCards.WTR.WTR_215_R
private def horizon := FabCards.ELE.ELE_213

private def board : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, ordinary, reaction, horizon]⟩, active := some payer,
      turn := 7, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 26).setLife opponent 26).setPool payer { resources := 3, actionPoints := 2 }

private def conquer (fromBanished : Bool) : Option Bool := do
  let (equipped, _) ← placeCard board opponent .head horizon
  let (s, first) ← placeCard equipped opponent .arsenal reaction
  let (s, second) ← placeCard s opponent .arsenal ordinary
  let (s, response) ← placeInHand s opponent reaction
  let (s, source) ← placeCard s payer (if fromBanished then .banished else .hand) card
  let s := if fromBanished then { s with activeEffects :=
    [{ id := 1, source, controller := payer, target := .obj source, op := .allowBanishedPlay none,
       timestamp := ⟨1⟩ }] } else s
  let attacked ← runActions s (⟨.player payer, .playCard source⟩ :: (passBoth ++ passBoth))
  let reacting ← runActions attacked (⟨.player opponent, .defendDone⟩ :: passBoth)
  let damaged ← runActions reacting passBoth
  let order := damaged.pendingTriggers.map fun t => Action.mk (.player payer) (.pickTrigger t.id)
  let queued ← runActions damaged (⟨.player payer, .pickTriggerStart payer⟩ :: order)
  let ready ← runActions queued [⟨.player payer, .pass⟩]
  let (settled, events) ← (step 64 ready ⟨.player opponent, .pass⟩).toOption
  let away := settled.zone (.player opponent .banished)
  let moved (original : ObjId) := events.any fun
    | .moved old new fromZone toZone =>
      old == original && fromZone == .player opponent .arsenal &&
        toZone == .player opponent .banished && away.contains new
    | _ => false
  return canPlayCard reacting opponent response == !fromBanished &&
    canPlayCard reacting opponent first == !fromBanished && moved first && moved second &&
    away.length == 2 && (settled.zone (.player opponent .arsenal)).isEmpty &&
    settled.lifeOf opponent == 20

#guard [false, true].all fun fromBanished => conquer fromBanished == some true

end FabTest.ArsenalSweepSimulations
