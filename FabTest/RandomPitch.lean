module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.RandomPitch

open Fab FabCards FabTest.CruSimulationFixtures

private def stock (name : String) (color : ColorStrip) (power : Int) (pitch : Nat) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := [.attack], color := some color, power := some power
      pitch := some pitch, cost := some { actionPoints := 1 } } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 1, actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (draw chooseHigh restricted : Bool) : Option Bool := do
  let card := PEN.PEN_008_Y
  let large := stock "Rip Off the Top blue pitch" .blue 6 3
  let small := stock "Rip Off the Top red pitch" .red 5 1
  let probe := stock "Rip Off the Top test attack" .red 2 1
  let (s, action) ← placeInHand (board [card, large, small, probe]) payer card
  let initial := if draw || !chooseHigh then small else large
  let (s, hand) ← placeInHand s payer initial
  let stocking ← if draw then (placeCard s payer .deck large).map Prod.fst else some s
  let effect : ContinuousEffect := {
    id := stocking.nextTimestamp, source := action, controller := payer, target := .player payer
    op := .cantPitchColor .blue, duration := .thisTurn, timestamp := ⟨stocking.nextTimestamp⟩ }
  let ready := if restricted then
      { stocking with activeEffects := [effect], nextTimestamp := stocking.nextTimestamp + 1 }
    else stocking
  let drawn ← runActions ready (act (.playCard action) :: passBoth)
  let resolved ← if draw then do
    let handCards := drawn.zone (.player payer .hand)
    let [drawnId] := handCards.filter (· != hand) | none
    let order := if chooseHigh then [drawnId, hand] else [hand, drawnId]
    runActions drawn [⟨.chance, .shuffleOrder order⟩]
    else some drawn
  let prevented := restricted && chooseHigh
  let bonus := chooseHigh && !restricted
  let pitch := resolved.zone (.player payer .pitch)
  let (continued, tag) ← placeInHand resolved payer probe
  let attacking ← runActions continued (act (.playCard tag) :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return card.wfBool && (resolved.poolOf payer).actionPoints == 1 &&
    (resolved.poolOf payer).resources == (if prevented then 0 else if chooseHigh then 3 else 1) &&
    pitch.length == (if prevented then 0 else 1) &&
    (resolved.zone (.player payer .hand)).length == ((if draw then 1 else 0) + (if prevented then 1 else 0)) &&
    resolved.pitchedMatchingThisTurn payer WTR.power6Filter == bonus &&
    linkAttackPower attacking link == (if bonus then 5 else 2)

#guard [false, true].all fun draw => [false, true].all fun high => [false, true].all fun restricted =>
  scenario draw high restricted == some true

end FabTest.RandomPitch
