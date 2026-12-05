module

import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.TokenConversion

open Fab FabCards FabTest.CruSimulationFixtures

private def copyNamedMight : CardDef :=
  { id := ⟨"conversion-fixture-might"⟩, front := { name := "Might", types := [.action], subtypes := [.aura] } }

private def choiceFor (s : GameState) (target : ObjId) : Option Nat := do
  let .chooseModal _ _ _ _ choices _ :: _ := s.pending | none
  choices.findIdx? fun effect =>
    match effect with
    | .prim (.choosePermanentsToDestroy _ _ choices _) => choices.getLast? == some target
    | _ => false

private def convert (card input reward : CardDef) (amount : Nat) : Option Bool := do
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[card, input, reward, copyNamedMight]⟩,
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase,
      pending := [.priority payer 0] }
  let board := (initial.setLife payer 20).setLife opponent 20
  let board := createTokens (createTokens board payer input.id 2) opponent input.id 2
  let rewardBoard := createTokens board opponent reward.id 1
  let (board, copy) ← placeCard rewardBoard payer .permanent copyNamedMight
  let [mine, spare] := (board.zone (.player payer .permanent)).filter (· != copy) | none
  let [first, second, retained] := board.zone (.player opponent .permanent) | none
  let others := [first, second, retained].filter fun id => (board.cardDefOf? id).any (·.id == input.id)
  let chosen := ([mine] ++ others).take amount
  let (s, hand) ← placeInHand board payer card
  let declared ← runActions s (⟨.player payer, .playCard hand⟩ :: passBoth)
  let selected ← chosen.foldlM (fun state id => do
    let index ← choiceFor state id
    runActions state [⟨.player payer, .pickMode index⟩]) declared
  let done ← if amount < 3 then runActions selected [⟨.player payer, .pickMode 0⟩] else some selected
  return card.wfBool && (choiceFor declared copy).isNone && (done.locate copy).isSome &&
    (done.locate spare).isSome && chosen.all (fun id => (done.locate id).isNone) &&
    controlledPermanentCount done payer reward.id == amount &&
    controlledPermanentCount done opponent reward.id == 1 &&
    controlledPermanentCount done payer input.id + controlledPermanentCount done opponent input.id == 4 - amount

#guard [0, 1, 2, 3].all fun amount =>
  convert SUP.SUP_025_B TCC.TCC_105 SUP.SUP_241 amount == some true &&
  convert SUP.SUP_088_B SUP.SUP_241 TCC.TCC_105 amount == some true

end FabTest.TokenConversion
