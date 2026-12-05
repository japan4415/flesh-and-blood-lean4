module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.BottomDeckRewards

open Fab FabCards FabTest.CruSimulationFixtures

private def targetHero := WTR.WTR_001

private def attack : CardDef :=
  { id := ⟨"Bottom-deck attack fixture"⟩
    front := { name := "Bottom-deck attack fixture", types := [.action], subtypes := [.attack] } }

private def filler : CardDef :=
  { id := ⟨"Bottom-deck non-attack fixture"⟩
    front := { name := "Bottom-deck non-attack fixture", types := [.action] } }

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel
      cards := ⟨[targetHero, attack, filler, DYN.DYN_244, DYN.DYN_246] ++ cards⟩
      active := some payer
      turn := 4
      turnOrder := [payer, opponent]
      phase := .actionPhase
      pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 1, resources := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def pick (id : Option ObjId) : Action := act (.pickShuffleCard id)

private def lost (targetSelf eligible accept : Bool) : Option Bool := do
  let owner := if targetSelf then payer else opponent
  let card := DTD.DTD_219_R
  let (s, _) ← placeCard (board [card]) payer .hero targetHero
  let (s, _) ← placeCard s opponent .hero targetHero
  let (s, source) ← placeInHand s payer card
  let (s, nonAttack) ← placeInHand s owner filler
  let (s, cardId) ← placeInHand s (if eligible then owner else if targetSelf then opponent else payer) attack
  let (s, _) ← placeCard s owner .deck filler
  let choosing ← runActions s ([act (.playCard source), act (.pickHeroTarget owner)] ++ passBoth)
  let options := legalActions choosing
  let (result, events) ← if eligible then
      if !accept && targetSelf then (step 64 choosing (pick none)).toOption
      else do
        let selected ← runActions choosing [pick (some cardId)]
        (step 64 selected (pick none)).toOption
    else do
      let acknowledged ← runActions choosing [pick none]
      some (acknowledged, [])
  let moved := eligible && (accept || !targetSelf)
  return card.wfBool && !options.contains (pick (some nonAttack)) &&
    (!eligible || options.contains (pick none) == targetSelf) &&
    events.contains (.revealed payer cardId attack.id) == moved &&
    (result.locate cardId).isNone == moved &&
    controlledPermanentCount result owner DYN.DYN_244.id == (if moved then 1 else 0) &&
    (result.poolOf payer).actionPoints == 1

#guard [true, false].all fun self => [true, false].all fun eligible => [true, false].all fun accept =>
  lost self eligible accept == some true

private def crown (hasArsenal : Bool) : Option Bool := do
  let card := PEN.PEN_215
  let (s, gear) ← placeCard (board [card]) payer .head card
  let (s, arsenal) ← placeCard s (if hasArsenal then payer else opponent) .arsenal attack
  let (s, _) ← placeCard s payer .deck filler
  let choosing ← runActions s (act (.activateAbility gear 0) :: passBoth)
  let final ← if hasArsenal then runActions choosing [pick (some arsenal), pick none] else some choosing
  return card.wfBool && final.locate gear == none &&
    final.locate arsenal == (if hasArsenal then none else some (.player opponent .arsenal)) &&
    (final.zone (.player payer .hand)).length == (if hasArsenal then 1 else 0) &&
    controlledPermanentCount final payer DYN.DYN_246.id == (if hasArsenal then 1 else 0)

#guard [true, false].all fun hasArsenal => crown hasArsenal == some true

end FabTest.BottomDeckRewards
