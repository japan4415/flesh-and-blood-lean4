module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.PenConditionalCardEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def sigil := ROS.ROS_210_B
private def hero := WTR.WTR_001

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[sigil, hero] ++ cards⟩, active := some payer, turn := 4,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 1, resources := 2 }

private def act (choice : ActionKind) : Action := ⟨.player payer, choice⟩

private def glyph (zone : Zone) (owner : PlayerId) (faceDown : Bool) (damage : Nat) : Option Bool := do
  let card := PEN.PEN_113_R
  let (s, source) ← placeInHand (board [card]) payer card
  let (s, target) ← placeCard s opponent .hero hero
  let paid ← runActions s [act (.playCard source), act (.pickObjectTarget target)]
  let (waiting, _) ← addObject paid zone
    { kind := .card ⟨paid.nextId⟩ sigil.id, owner, controller := owner, faceDown, timestamp := ⟨0⟩ } .bottom
  let result ← runActions waiting passBoth
  return card.wfBool && result.lifeOf opponent == 40 - damage

#guard glyph (.player payer .permanent) payer false 6 == some true
#guard glyph .stack payer false 6 == some true
#guard glyph (.player opponent .permanent) opponent false 4 == some true
#guard glyph (.player payer .permanent) payer true 4 == some true
#guard glyph (.player payer .hand) payer false 4 == some true

private def grip : Option Bool := do
  let card := PEN.PEN_317
  let (s, id) ← placeCard (board [card]) payer .arms card
  let (filled, hand) ← placeInHand s payer sigil
  let (emptied, _) ← moveRuleObj filled hand (.player payer .graveyard)
  let (defending, same) ← moveRuleObj emptied id .combatChain
  return card.wfBool && objEffectiveDefense s id == some 3 &&
    objEffectiveDefense filled id == some 0 && same == id && objEffectiveDefense defending id == some 3

#guard grip == some true

end FabTest.PenConditionalCardEffects
