module

import FabCards.DTD
import FabCards.MON
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.MON
meta import FabTest.CruSimulationFixtures

namespace FabTest.RandomBanishPaymentSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def sixPower : CardDef :=
  { id := ⟨"random-banish-six-power"⟩
    front := {
      name := "Six-power fixture", types := [.action], subtypes := [.attack],
      pitch := some 3, cost := some { actionPoints := 1 }, power := some 6 } }

private def lowPower : CardDef :=
  { sixPower with id := ⟨"random-banish-low-power"⟩
                  front := { sixPower.front with name := "Low-power fixture", power := some 2 } }

private def board (card : CardDef) (resources : Nat) : GameState :=
  let start : GameState := {
    config := GameConfig.ccDuel, cards := ⟨[card, sixPower, lowPower]⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  (((start.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources })

private def payGraveyard (card : CardDef) (selectSix : Bool) : Option GameState := do
  let initial := board card 10
  let (empty, source) ← placeInHand initial payer card
  if canPlayCard empty payer source then none else
  let pile := Zone.player payer .graveyard
  let (s, one) ← placeCard empty payer .graveyard lowPower
  let (s, two) ← placeCard s payer .graveyard lowPower
  let (s, three) ← placeCard s payer .graveyard lowPower
  let (s, high) ← placeCard s payer .graveyard sixPower
  let sampling ← runActions s [⟨.player payer, .playCard source⟩]
  let .chanceShuffle zone :: _ := sampling.pending | none
  if zone != pile || !(sampling.zone (.player payer .banished)).isEmpty then none else
  let order := if selectSix then [high, one, two, three] else [one, two, three, high]
  let paid ← runActions sampling [⟨.chance, .shuffleOrder order⟩]
  if (paid.zone pile).length != 1 || (paid.zone (.player payer .banished)).length != 3 then none
  else runActions paid passBoth

private def monarch (selectSix : Bool) : Option Bool := do
  let card := MON.MON_126_R
  let resolved ← payGraveyard card selectSix
  let link ← resolved.combat.bind CombatChain.activeLink?
  let expected := (card.front.power.getD 0).toNat + if selectSix then 3 else 0
  return linkAttackPower resolved link == expected &&
    link.effectCostBanished.any (cardFaceMatches { minPower := some 6 }) == selectSix

#guard monarch true == some true
#guard monarch false == some true

private def payHand (card : CardDef) (banished : CardDef) : Option (GameState × GameState) := do
  let start := board card 0
  let (s, source) ← placeInHand start payer card
  let (s, pitch) ← placeInHand s payer lowPower
  let (s, selected) ← placeInHand s payer banished
  let pending ← runActions s [⟨.player payer, .playCard source⟩]
  let cancelled ← runActions pending [⟨.player payer, .cancelPlay⟩]
  if cancelled.zone (.player payer .hand) != s.zone (.player payer .hand) ||
      cancelled.poolOf payer != s.poolOf payer then none else
  let paid ← runActions pending [⟨.player payer, .pitchCard pitch⟩]
  if paid.locate selected != none || (paid.zone (.player payer .pitch)).length != 1 ||
      (paid.zone (.player payer .banished)).length != 1 then none
  else return (pending, paid)

private def ramRaider (selected : CardDef) (expected : Bool) : Option Bool := do
  let (_, paid) ← payHand DTD.DTD_112_R selected
  let resolved ← runActions paid passBoth
  let link ← resolved.combat.bind CombatChain.activeLink?
  return linkHasKeyword resolved link .goAgain == expected &&
    link.effectCostBanished.any (cardFaceMatches { minPower := some 6 }) == expected

#guard ramRaider sixPower true == some true
#guard ramRaider lowPower false == some true

private def requireRemainingHand : Option Bool := do
  let card := DTD.DTD_112_R
  let (s, source) ← placeInHand (board card 0) payer card
  let (s, pitch) ← placeInHand s payer lowPower
  let announced ← runActions s [⟨.player payer, .playCard source⟩]
  return !(legalActions announced).contains ⟨.player payer, .pitchCard pitch⟩ &&
    (legalActions announced).contains ⟨.player payer, .cancelPlay⟩

#guard requireRemainingHand == some true

end FabTest.RandomBanishPaymentSimulations
