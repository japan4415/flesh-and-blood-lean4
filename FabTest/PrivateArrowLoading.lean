module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.PrivateArrowLoading

open Fab FabCards FabTest.CruSimulationFixtures

private def plain := WTR.WTR_203_R
private def bow := ARC.ARC_040
private def arrow := SEA.SEA_092_B
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def passOther : Action := ⟨.player opponent, .pass⟩

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨plain :: bow :: arrow :: cards⟩, turn := 6, phase := .actionPhase,
    active := some payer, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 2, resources := 8 }

private def loading (action topCard : CardDef) : Option (GameState × ObjId × List Event) := do
  let (s, _) ← placeCard (board [action, topCard]) payer .weapon bow
  let (s, top) ← placeCard s payer .deck topCard
  let (s, hand) ← placeInHand s payer action
  let announced ← runActions s [act (.playCard hand), act .pass]
  let (choosing, events) ← (step 64 announced passOther).toOption
  return (choosing, top, events)

private def load (card : CardDef) (bonus : ArsenalEntryBonus) (accept : Bool) : Option Bool := do
  let (choosing, top, events) ← loading card arrow
  let .chooseShuffleCards player 1 [id] _ _ (some choice) :: _ := choosing.pending | none
  let confirm := act (.pickShuffleCard none)
  let loaded ← runActions choosing (if accept then [act (.pickShuffleCard (some top)), confirm] else [confirm])
  let noPublicReveal := events.all fun
    | .revealed _ candidate _ | .madePublic _ candidate _ => candidate != top
    | _ => true
  let privateLook := player == payer && id == top && choice.viewedCards == some [top] && noPublicReveal
  if !accept then
    return privateLook && loaded.locate top == some (.player payer .deck) &&
      (loaded.zone (.player payer .arsenal)).isEmpty
  let [arsenal] := loaded.zone (.player payer .arsenal) | none
  let attacked ← runActions loaded (act (.playCard arsenal) :: passBoth)
  let link ← attacked.combat.bind CombatChain.activeLink?
  let expectedPower := arrow.front.power.getD 0 + (match bonus with | .power amount => amount | _ => 0)
  let matchingKeyword := match bonus with
    | .keyword keyword => linkHasKeyword attacked link keyword
    | _ => !linkHasKeyword attacked link .goAgain && !linkHasKeyword attacked link .overpower
  return privateLook && (loaded.obj? arsenal).any (!·.faceDown) &&
    linkAttackPower attacked link == expectedPower && matchingKeyword

#guard [true, false].all fun accept =>
  load SEA.SEA_103_B (.power 1) accept == some true &&
  load SEA.SEA_104_B (.keyword .goAgain) accept == some true &&
  load SEA.SEA_105_B (.keyword .overpower) accept == some true

private def nonArrow : Option Bool := do
  let (choosing, top, _) ← loading SEA.SEA_103_B plain
  let .chooseShuffleCards p 0 [] _ _ (some choice) :: _ := choosing.pending | none
  let done ← runActions choosing [act (.pickShuffleCard none)]
  return p == payer && choice.viewedCards == some [top] && done.locate top == some (.player payer .deck)

#guard nonArrow == some true

private def scouting : Option Bool := do
  let card := SEA.SEA_109_R
  let deck := Zone.player payer .deck
  let arsenal := Zone.player payer .arsenal
  let (s, privateCard) ← placeCard (board [card]) payer .deck plain
  let (s, top) ← placeCard s payer .deck card
  let (placed, loaded) ← moveObj s top arsenal .top false
  let queued := queueRuleEventTriggers placed [.moved top loaded deck arsenal] (before := some s)
  let (hidden, hiddenId) ← moveObj s top arsenal .top true
  let faceUp := updateSingleObject hidden hiddenId (fun object => { object with faceDown := false })
  let flipped := queueRuleEventTriggers faceUp [.madePublic payer hiddenId card.id] (before := some hidden)
  let (waiting, _) ← (advance 64 { queued with pending := [.flushTriggers, .priority payer 0] } []).toOption
  let choosing ← resolveSingleTrigger waiting
  let pendingLook ← runActions choosing [act (.pickMay true)]
  let .chooseShuffleCards p 0 [] _ _ (some choice) :: _ := pendingLook.pending | none
  return flipped.pendingTriggers.isEmpty && p == payer && choice.viewedCards == some [privateCard] &&
    pendingLook.locate privateCard == some deck

#guard scouting == some true

end FabTest.PrivateArrowLoading
