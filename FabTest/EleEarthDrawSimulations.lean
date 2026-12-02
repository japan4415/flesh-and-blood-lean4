module

import FabTest.CruSimulationFixtures
import FabCards.ThroughEle
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughEle

/-! # Tales of Aria Earth cards that move an arsenal card to draw -/

namespace FabTest.EleEarthDrawSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 1 }

-- ELE118 pays the arsenal component before drawing. A failed payment
-- restores both cards, and a short deck can return the paid physical card.
private def tome (faceDown full fromArsenal : Bool) : Option Bool := do
  let tome ← FabCards.throughEleDB.find? ⟨"ELE_118_B"⟩
  let material (name : String) : CardDef := { id := ⟨name⟩, front := { name, types := [.action] } }
  let saved := material "Test arsenal card paid into the deck"
  let other := material "Test existing deck card"
  let origin := if fromArsenal then ZoneKind.arsenal else .hand
  let (holding, source) ← placeCard (board [tome, saved, other]) payer origin tome
  let (withCard, selected) ← placeCard holding payer .arsenal saved
  let hidden := updateSingleObject withCard selected (fun obj => { obj with faceDown })
  let ready ← (List.replicate (if full then 4 else 1) other).foldlM
    (fun state card => (placeCard state payer .deck card).map Prod.fst) hidden
  let play : Action := ⟨.player payer, .playCard source⟩
  let picking ← runActions ready [play]
  let pick (id : ObjId) : Action := ⟨.player payer, .pickHandCostCard id⟩
  let rolledBack ← runActions picking [⟨.player payer, .cancelPlay⟩]
  let (paid, es) ← (step 64 picking (pick selected)).toOption
  let paidCard ← es.findSome? fun
    | .moved old newId (.player p .arsenal) (.player q .deck) =>
      if old == selected && p == payer && q == payer then some newId else none
    | _ => none
  let responded ← runActions paid [⟨.player payer, .pass⟩]
  let (resolved, drawEvents) ← (step 64 responded ⟨.player opponent, .pass⟩).toOption
  let shelf := Zone.player payer .hand
  let drawn := (resolved.zone shelf).filterMap resolved.cardDefOf? |>.map (·.id)
  let moves := drawEvents.countP fun
    | .drawn player _ => player == payer
    | _ => false
  return !(legalActions holding).contains play && (legalActions picking).contains (pick selected) &&
    !(legalActions picking).contains (pick source) && rolledBack.locate selected == some (.player payer .arsenal) &&
    rolledBack.locate source == some (.player payer origin) && (rolledBack.poolOf payer).actionPoints == 1 &&
    (paid.zone (.player payer .arsenal)).isEmpty && (paid.zone (.player payer .deck)).getLast? == some paidCard &&
    (paid.poolOf payer).resources == 1 && (paid.poolOf payer).actionPoints == 0 &&
    (resolved.poolOf payer).actionPoints == 1 && moves == (if full then 3 else 2) &&
    drawn == (if full then [other.id, other.id, other.id] else [saved.id, other.id]) &&
    (resolved.zone (.player payer .deck)).length == (if full then 2 else 0)

#guard [true, false].all fun faceDown => [true, false].all fun full => [true, false].all fun fromArsenal =>
  tome faceDown full fromArsenal == some true

end FabTest.EleEarthDrawSimulations
