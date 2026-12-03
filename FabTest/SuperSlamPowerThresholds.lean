module

import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.SuperSlamPowerThresholds

open Fab FabCards FabTest.CruSimulationFixtures

private def filler := WTR.WTR_203_R
private def aura : CardDef :=
  { id := ⟨"Fixture aura"⟩, front := { name := "Fixture aura", subtypes := [.aura] } }
private def item : CardDef :=
  { id := ⟨"Fixture item"⟩, front := { name := "Fixture item", subtypes := [.item] } }
private def orator : CardDef :=
  { id := ⟨"Fixture six-power defender"⟩
    front := {
      name := "Fixture defender", types := [.action], subtypes := [.attack],
      power := some 6, defense := some 2 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [filler, aura, item, orator]⟩,
    active := some payer, turn := 7, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 40).setPool payer { resources := 10, actionPoints := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def startAttack (s : GameState) (card : CardDef) : Option GameState := do
  let (s, attack) ← placeInHand s payer card
  runActions s (act (.playCard attack) :: passBoth ++ passBoth)

private def reaction (s : GameState) (amount : Int) : Option GameState := do
  let card : CardDef := {
    id := ⟨if amount < 0 then "Fixture reduce power" else "Fixture add power"⟩
    front := {
      name := "Fixture reaction", types := [.attackReaction], cost := some {},
      playEffect := some { body := .grant (.obj .currentAttack) (.addPower (.const amount)) .thisChainLink } } }
  let s := { s with cards := ⟨card :: s.cards.cards⟩ }
  let (s, id) ← placeInHand s payer card
  runActions s (act (.playCard id) :: passBoth)

private def attackPower (s : GameState) : Option Nat := activeAttackPower? s

private def nonSustaining : Option Bool := do
  let card := SUP.SUP_172_Y
  let declared ← startAttack (board [card]) card
  let ready ← runActions declared (defend .defendDone :: passBoth)
  let high ← reaction ready 2
  let normal ← reaction high (-2)
  return [ready, high, normal].map attackPower == [some 3, some 6, some 3]

#guard nonSustaining == some true

private def activeReward (card : CardDef) (qualifies : Bool) : Option Bool := do
  let (s, hand) ← placeInHand (board [card]) opponent filler
  let (s, arsenal) ← placeCard s opponent .arsenal filler
  let (s, _) ← placeCard s opponent .deck filler
  let (s, _) ← placeCard s opponent .deck filler
  let (s, _) ← placeCard s opponent .deck filler
  let (s, _) ← placeCard s opponent .deck filler
  let (s, firstAura) ← placeCard s opponent .permanent aura
  let (s, secondAura) ← placeCard s opponent .permanent aura
  let (s, itemId) ← placeCard s opponent .permanent item
  let (s, ownAura) ← placeCard s payer .permanent aura
  let attacked ← startAttack s card
  let ready ← runActions attacked (defend .defendDone :: passBoth)
  let enhanced ← reaction ready (if qualifies then 9 else 8)
  let hit ← runActions enhanced passBoth
  let done ← if qualifies then resolveSingleTrigger hit else some hit
  let discarded := card.id == SUP.SUP_172_Y.id && qualifies
  let deckDestroyed := card.id == SUP.SUP_173_Y.id && qualifies
  let aurasDestroyed := card.id == SUP.SUP_174_Y.id && qualifies
  return attackPower enhanced == some (if qualifies then 13 else 12) &&
    (done.locate hand).isNone == discarded && (done.locate arsenal).isSome &&
    (done.zone (.player opponent .deck)).length == (if deckDestroyed then 1 else 4) &&
    (done.locate firstAura).isNone == aurasDestroyed && (done.locate secondAura).isNone == aurasDestroyed &&
    (done.locate ownAura).isSome && (done.locate itemId).isSome && done.pendingTriggers.isEmpty

#guard [SUP.SUP_172_Y, SUP.SUP_173_Y, SUP.SUP_174_Y].all fun card =>
  [false, true].all fun qualifies => activeReward card qualifies == some true

private def crush (card : CardDef) (blocked : Bool) : Option Bool := do
  let (s, held) ← placeInHand (board [card]) opponent filler
  let (s, guardId) ← placeInHand s opponent orator
  let (s, auraId) ← placeCard s opponent .permanent aura
  let (s, arsenalId) ← placeCard s opponent .arsenal filler
  let attacked ← startAttack s card
  let actions := (if blocked then [defend (.defendCard guardId)] else []) ++ [defend .defendDone] ++ passBoth
  let ready ← runActions attacked actions
  let enhanced ← reaction ready 1
  let hit ← runActions enhanced passBoth
  let discarded := card.id == SUP.SUP_192_Y.id && !blocked
  let resolved ← if blocked then some hit else resolveSingleTrigger hit
  let done ← if discarded then runActions resolved [defend (.pickDiscardCard held)] else some resolved
  let auraDestroyed := card.id == SUP.SUP_193_Y.id && !blocked
  let arsenalDestroyed := card.id == SUP.SUP_194_Y.id && !blocked
  return hit.lifeOf opponent == (if blocked then 37 else 35) &&
    (done.zone (.player opponent .hand)).length == (2 - (if blocked || discarded then 1 else 0)) &&
    (done.locate held).isNone == discarded && (done.locate auraId).isNone == auraDestroyed &&
    (done.locate arsenalId).isNone == arsenalDestroyed

#guard [SUP.SUP_192_Y, SUP.SUP_193_Y, SUP.SUP_194_Y].all fun card =>
  [false, true].all fun blocked => crush card blocked == some true

private def strength (block : Bool) : Option Bool := do
  let card := SUP.SUP_128_R
  let (s, guardId) ← placeInHand (board [card]) opponent orator
  let attacked ← startAttack s card
  let declared ← runActions attacked
    ((if block then [defend (.defendCard guardId)] else []) ++ [defend .defendDone])
  return attackPower declared == some ((card.front.power.getD 0 - if block then 1 else 0).toNat)

#guard [false, true].all fun block => strength block == some true

private def tempest (prior : Nat) (combo : Bool) : Option Bool := do
  let card := SUP.SUP_246_Y
  let preceding := if combo then WTR.WTR_107_R else filler
  let (s, previous) ← placeCard (board [card, preceding]) payer .graveyard preceding
  let (s, previous) ← moveObj s previous .combatChain
  let link : ChainLink := {
    linkId := ⟨prior⟩, attacker := payer, defender := opponent, attack := some previous,
    attackLki := captureLki s previous payer }
  let earlier := { link with linkId := ⟨1⟩, attack := none }
  let links := if prior == 1 then [link] else [earlier, link]
  let s := { s with combat := some { step := .resolution, links } }
  let entered ← startAttack s card
  let live ← entered.combat.bind CombatChain.activeLink?
  return linkAttackPower entered live == (if combo then 5 else 3) &&
    linkHasKeyword entered live .goAgain == (prior == 2)

#guard [1, 2].all fun prior => [false, true].all fun combo => tempest prior combo == some true

end FabTest.SuperSlamPowerThresholds
