module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.DeckLookAndDefenseDiscard

open Fab FabCards FabTest.CruSimulationFixtures

private def stock (name : String) (color : ColorStrip) (power : Int) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := [.attack], color := some color, power := some power
      cost := some { actionPoints := 1 } } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def buzzard (draw chooseHigh : Bool) : Option Bool := do
  let card := PEN.PEN_002
  let attack := stock "Buzzard Helm attack" .red 6
  let high := stock "Buzzard Helm high discard" .blue 6
  let low := stock "Buzzard Helm low discard" .blue 5
  let (s, helm) ← placeCard (board [card, attack, high, low]) opponent .head card
  let (s, attacking) ← placeInHand s payer attack
  let holding := if draw || !chooseHigh then low else high
  let (s, hand) ← placeInHand s opponent holding
  let stocked ← if draw then (placeCard s opponent .deck high).map Prod.fst else some s
  let aimed ← runActions stocked (act (.playCard attacking) :: passBoth ++ passBoth)
  let blocked ← runActions aimed [defAct (.defendCard helm), defAct .defendDone]
  let sample ← resolveSingleTrigger blocked
  let done ← if draw then do
    let handCards := sample.zone (.player opponent .hand)
    let [drawn] := handCards.filter (· != hand) | none
    let ordered := if chooseHigh then [drawn, hand] else [hand, drawn]
    runActions sample [⟨.chance, .shuffleOrder ordered⟩]
    else some sample
  let [discarded] := done.zone (.player opponent .graveyard) | none
  return card.wfBool && ((done.characteristics helm).bind (·.defense)) == some (if chooseHigh then 2 else 1) &&
    (done.cardDefOf? discarded).any (·.id == (if chooseHigh then high.id else low.id)) &&
    (done.zone (.player opponent .deck)).isEmpty &&
    (done.zone (.player opponent .hand)).length == (if draw then 1 else 0)

#guard [false, true].all fun draw => [false, true].all fun high => buzzard draw high == some true

private def prick (color : Option ColorStrip) : Option Bool := do
  let card := PEN.PEN_302_R
  let filler := stock "Snarky Prick top check" (color.getD .blue) 3
  let (s, attacker) ← placeInHand (board [card, filler]) payer card
  let (ready, original) ← match color with
    | none => some (s, none)
    | some _ => (placeCard s opponent .deck filler).map (fun (next, id) => (next, some id))
  let declared ← runActions ready (act (.playCard attacker) :: passBoth)
  let inspecting ← resolveSingleTrigger declared
  let close := act (.pickShuffleCard none)
  let choices := legalActions inspecting
  let settled ← if color.isSome then runActions inspecting [close] else some inspecting
  let link ← settled.combat.bind CombatChain.activeLink?
  let eligible := color == some .red
  let inspectionMatches := match inspecting.pending.head? with
    | some (.chooseShuffleCards who 0 [] [] false (some selection)) =>
      who == payer && selection.viewedCards == some original.toList &&
        choices.contains close && !choices.contains (defAct (.pickShuffleCard none))
    | _ => color.isNone
  return card.wfBool && inspectionMatches &&
    linkAttackPower settled link == (if eligible then 5 else 1) &&
    (settled.zone (.player opponent .deck)) == (if eligible then [] else original.toList) &&
    (settled.zone (.player opponent .graveyard)).length == (if eligible then 1 else 0)

#guard [none, some ColorStrip.red, some .blue].all fun color => prick color == some true

end FabTest.DeckLookAndDefenseDiscard
