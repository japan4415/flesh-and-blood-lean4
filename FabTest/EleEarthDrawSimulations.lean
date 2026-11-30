module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Tales of Aria Earth cards that move an arsenal card to draw -/

namespace FabTest.EleEarthDrawSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 1 }

private def payArsenal (state : GameState) (source selected : ObjId) :
    Option (GameState × List Event) := do
  let arsenal := Zone.player payer .arsenal
  if state.locate selected != some arsenal then none else
    let (announced, events) ← applyFrame state ⟨.player payer, .playCard source⟩
    let deck := Zone.player payer .deck
    let (moved, id) ← moveObj announced selected deck .bottom true
    (advance 64 moved (events ++ [.moved selected id arsenal deck])).toOption

-- ELE118 pays the arsenal component before drawing. A failed payment
-- restores both cards, and a short deck can return the paid physical card.
private def tome (faceDown full : Bool) : Option Bool := do
  let tome : CardDef :=
    { id := ⟨"simulation-arsenal-paid-draw-three"⟩
      front := { name := "Test three-card draw", types := [.action], keywords := [.goAgain],
                 supertypes := [.talent .earth], cost := some { resources := 3, actionPoints := 1 },
                 defense := some 2, playEffect := some { body := .prim (.draw .controller (.const 3)) } } }
  let material (name : String) : CardDef := { id := ⟨name⟩, front := { name, types := [.action] } }
  let saved := material "Test arsenal card paid into the deck"
  let other := material "Test existing deck card"
  let (holding, source) ← placeInHand (board [tome, saved, other]) payer tome
  let (withCard, selected) ← placeCard holding payer .arsenal saved
  let hidden := updateSingleObject withCard selected (fun obj => { obj with faceDown })
  let ready ← (List.replicate (if full then 4 else 1) other).foldlM
    (fun state card => (placeCard state payer .deck card).map Prod.fst) hidden
  let fail := ready.setPool payer { actionPoints := 1 }
  let (rolledBack, _) ← payArsenal fail source selected
  let (paid, es) ← payArsenal ready source selected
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
  return (payArsenal holding source selected).isNone && rolledBack.locate selected == some (.player payer .arsenal) &&
    rolledBack.locate source == some shelf && (rolledBack.poolOf payer).actionPoints == 1 &&
    (paid.zone (.player payer .arsenal)).isEmpty && (paid.zone (.player payer .deck)).getLast? == some paidCard &&
    (paid.poolOf payer).resources == 1 && (paid.poolOf payer).actionPoints == 0 &&
    (resolved.poolOf payer).actionPoints == 1 && moves == (if full then 3 else 2) &&
    drawn == (if full then [other.id, other.id, other.id] else [saved.id, other.id]) &&
    (resolved.zone (.player payer .deck)).length == (if full then 2 else 0)

#guard [true, false].all fun faceDown => [true, false].all fun full =>
  tome faceDown full == some true

end FabTest.EleEarthDrawSimulations
