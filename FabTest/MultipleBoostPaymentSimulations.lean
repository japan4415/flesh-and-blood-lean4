module

import FabCards.EVO
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.MultipleBoostPaymentSimulations

open Fab FabTest.CruSimulationFixtures

private def twin := FabCards.EVO.EVO_142_R
private def plain := FabCards.WTR.WTR_203_R
private def evo : CardDef :=
  { id := ⟨"multi-boost-fixture-evo"⟩
    front := {
      name := "Fixture Evo", types := [.action], subtypes := [.evo],
      supertypes := [.class_ .mechanologist], cost := some {} } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨twin :: plain :: evo :: cards⟩, active := some payer, turn := 4,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { actionPoints := 1, resources := 5 }

private def pay (answer : Bool) : Action := ⟨.player payer, .pickMay answer⟩

private def twinDrive (first second : Bool) : Option Bool := do
  let (s, deckSecond) ← placeCard (board []) payer .deck evo
  let (s, deckFirst) ← placeCard s payer .deck plain
  let (s, source) ← placeInHand s payer twin
  let paid ← runActions s [⟨.player payer, .playCard source⟩, pay first, pay second]
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  let count := (if first then 1 else 0) + (if second then 1 else 0)
  let faces := ([plain.front.name, evo.front.name].take count)
  return (paid.poolOf payer).resources == 3 && (paid.poolOf payer).actionPoints == 0 &&
    link.boostBanishedForPlay.map (·.name) == faces &&
    (paid.zone (.player payer .deck)).length == 2 - count &&
    paid.boostsThisTurn.count payer == count &&
    (paid.locate deckFirst).isSome == (count == 0) && (paid.locate deckSecond).isSome == (count < 2) &&
    linkHasKeyword attacking link .goAgain == (count == 2)

#guard [false, true].all fun first => [false, true].all fun second =>
  twinDrive first second == some true

private def limitedOffer : Option Bool := do
  let (s, _) ← placeCard (board []) payer .deck evo
  let (s, source) ← placeInHand s payer twin
  let paid ← runActions s [⟨.player payer, .playCard source⟩, pay true]
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (paid.zone (.player payer .deck)).isEmpty && link.boostBanishedForPlay.length == 1 &&
    linkHasKeyword attacking link .goAgain

#guard limitedOffer == some true

private def hardcore (card : CardDef) (boosted : Bool) : Option Bool := do
  let (s, item) ← placeCard (board [card]) payer .deck evo
  let processed := if boosted then (applyBoost s payer false).1 else (banishManyObjs s payer false [item]).1
  let (s, source) ← placeInHand processed payer card
  let entered ← runActions s (⟨.player payer, .playCard source⟩ :: passBoth)
  let link ← entered.combat.bind CombatChain.activeLink?
  return linkAttackPower entered link == card.front.power.getD 0 + if boosted then 1 else 0

#guard [FabCards.PEN.PEN_072_R, FabCards.PEN.PEN_073_Y, FabCards.PEN.PEN_074_B].all fun card =>
  hardcore card false == some true && hardcore card true == some true

end FabTest.MultipleBoostPaymentSimulations
