module

import FabCards.ELE
import FabTest.CruSimulationFixtures
meta import FabCards.ELE
meta import FabTest.CruSimulationFixtures

namespace FabTest.ColdWavePaymentSimulations

open Fab FabTest.CruSimulationFixtures

private def bow : CardDef :=
  { id := ⟨"cold-wave-legal-bow"⟩, front := { name := "Bow fixture", types := [.weapon], subtypes := [.bow] } }

private def ice := FabCards.ELE.ELE_160_R

private def instant : CardDef :=
  { id := ⟨"cold-wave-instant-payee"⟩
    front := { name := "Instant fixture", types := [.instant], cost := some { resources := 1 } } }

private def gear : CardDef :=
  { id := ⟨"cold-wave-activation-payee"⟩
    front :=
      { name := "Equipment fixture", types := [.equipment], subtypes := [.head],
        abilities := [.activated .instant false { resources := 1 } [] none false { body := .nop }] } }

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, ice, bow, instant, gear]⟩,
      turn := 4, phase := .actionPhase, active := some payer, turnOrder := [payer, opponent],
      pending := [.priority payer 0] }
  let s := ((s.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 1, resources := 8 }
  s.setPool opponent { resources := 4 }

private def exercise (card : CardDef) (fuse : Bool) : Option Bool := do
  let (s, _) ← placeCard (board card) payer .weapon bow
  let (s, id) ← placeCard s payer .arsenal card
  let (s, source) ← placeInHand s payer ice
  let (s, spell) ← placeInHand s opponent instant
  let (s, equipment) ← placeCard s opponent .head gear
  let paying : List Action := [⟨.player payer, .playCard id⟩, ⟨.player payer, .pickMay fuse⟩]
  let reveal : List Action := if fuse then [⟨.player payer, .pickHandCostCard source⟩] else []
  let attacked ← runActions s (paying ++ reveal ++ passBoth)
  let applied ← if fuse then do
    let [trigger] := attacked.pendingTriggers | none
    runActions attacked ([⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
    else some attacked
  let priority ← runActions applied [⟨.player payer, .pass⟩]
  let afterPlay ← runActions priority [⟨.player opponent, .playCard spell⟩]
  let afterActivation ← runActions priority [⟨.player opponent, .activateAbility equipment 0⟩]
  let paid := if fuse then 2 else 1
  return (afterPlay.poolOf opponent).resources == 4 - paid &&
    (afterActivation.poolOf opponent).resources == 4 - paid &&
    paymentResourceSurcharge applied payer == 0 &&
    paymentResourceSurcharge applied.finishTurnEffects opponent == 0

#guard [FabCards.ELE.ELE_038_R, FabCards.ELE.ELE_039_Y, FabCards.ELE.ELE_040_B].all
  fun card => exercise card true == some true && exercise card false == some true

end FabTest.ColdWavePaymentSimulations
