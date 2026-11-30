module

import FabCards.UPR
import FabCards.DYN
import FabCards.OMN
import FabCards.MST
import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabCards.DYN
meta import FabCards.OMN
meta import FabCards.MST
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.OptAndDrawSimulations

open Fab FabTest.CruSimulationFixtures

private def deckTop := FabCards.WTR.WTR_203_R
private def spare := FabCards.WTR.WTR_204_Y

private def board (main : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[main, deckTop, spare]⟩, turn := 4, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 8 }

private def settle : Nat → GameState → Option GameState
  | 0, _ => none
  | fuel + 1, s => do
    let next := (legalFrameActions s).find? fun action =>
      match action.kind with
      | .pickTriggerStart start => start == payer
      | .pickTrigger .. => true
      | .pass => !(s.zone .stack).isEmpty
      | _ => false
    if let some action := next then
      let state ← runActions s [action]
      settle fuel state
    else some s

private def started (s : GameState) (card : CardDef) (zone : ZoneKind := .hand) : Option GameState := do
  let (ready, id) ← placeCard s payer zone card
  runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)

private def inHand (s : GameState) (player : PlayerId) (expected : CardId) : Bool :=
  (s.zone (.player player .hand)).any (fun id => (s.cardDefOf? id).any (·.id == expected))

private def ripples (card : CardDef) (number : Nat) : Option Bool := do
  let (s, aura) ← placeCard (board card) payer .permanent card
  let (s, _) ← placeCard s payer .deck deckTop
  let (queued, _) ← (advance 64 { s with pending := [.endPhaseStart payer] } []).toOption
  let first ← settle 12 queued
  let done ← (List.range number).foldlM (fun waiting _ => do
    let .chooseOpt player _ _ _ _ :: _ := waiting.pending | none
    if player != payer || !(waiting.zone (.player payer .hand)).isEmpty then none else
      runActions waiting [⟨.player payer, .optPick true⟩]) first
  return (done.locate aura).isNone && inHand done payer deckTop.id &&
    !(done.pending.any fun frame => match frame with | .chooseOpt .. => true | _ => false)

#guard ripples FabCards.UPR.UPR_176_R 3 == some true
#guard ripples FabCards.UPR.UPR_177_Y 2 == some true
#guard ripples FabCards.UPR.UPR_178_B 1 == some true

private def trade (card : CardDef) (arsenal : Bool) : Option Bool := do
  let (s, discard) ← placeInHand (board card) payer spare
  let (s, _) ← placeCard s payer .deck deckTop
  let opened ← started s card (if arsenal then .arsenal else .hand)
  let deciding ← settle 12 opened
  let spent ← runActions deciding [⟨.player payer, .pickMay true⟩, ⟨.player payer, .pickDiscardCard discard⟩]
  let kept ← runActions deciding [⟨.player payer, .pickMay false⟩]
  let link ← spent.combat.bind CombatChain.activeLink?
  return linkHasKeyword spent link .goAgain == arsenal && inHand spent payer deckTop.id &&
    !(inHand spent payer spare.id) && inHand kept payer spare.id && !(inHand kept payer deckTop.id)

#guard [FabCards.UPR.UPR_212_R, FabCards.UPR.UPR_213_Y, FabCards.UPR.UPR_214_B].all
  fun card => trade card true == some true && trade card false == some true

private def tome : Option Bool := do
  let card := FabCards.DYN.DYN_217_B
  let (s, aura) ← placeCard (board card) payer .permanent card
  let (s, _) ← placeCard s payer .deck deckTop
  let (waiting, _) ← (advance 64 { s with pending := [.actionPhaseStart payer] } []).toOption
  let done ← settle 12 waiting
  return (done.locate aura).isNone && inHand done payer deckTop.id

#guard tome == some true

private def thoughts (card : CardDef) : Option Bool := do
  let (s, id) ← placeCard (board card) payer .deck deckTop
  let opened ← started s card
  let choosing ← settle 12 opened
  let .chooseOpt player revealed _ _ _ :: _ := choosing.pending | none
  return player == payer && revealed == id

#guard [FabCards.OMN.OMN_219_R, FabCards.OMN.OMN_220_Y, FabCards.OMN.OMN_221_B].all fun card =>
  thoughts card == some true

private def emissary : Option Bool := do
  let card := FabCards.MST.MST_197_R
  let (s, held) ← placeInHand (board card) payer spare
  let (s, _) ← placeCard s payer .deck deckTop
  let opened ← started s card
  let waiting ← settle 12 opened
  let done ← runActions waiting [⟨.player payer, .pickMay true⟩, ⟨.player payer, .handToDeckPick held⟩]
  let [bottom] ← some (done.zone (.player payer .deck)) | none
  return inHand done payer deckTop.id && (done.cardDefOf? bottom).any (·.id == spare.id)

#guard emissary == some true

private def hostile : Option Bool := do
  let card := FabCards.MPG.MPG_033_R
  let (s, _) ← placeCard (board card) opponent .deck deckTop
  let attacking ← started s card
  let drawn ← settle 12 attacking
  let defend ← runActions drawn passBoth
  let dealt ← runActions defend (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let discarded ← settle 12 dealt
  let [id] ← some (discarded.zone (.player opponent .graveyard)) | none
  return inHand drawn opponent deckTop.id && !(inHand discarded opponent deckTop.id) &&
    (discarded.cardDefOf? id).any (·.id == deckTop.id)

#guard hostile == some true

end FabTest.OptAndDrawSimulations
