module

import FabCards.UPR
import FabCards.SEA
import FabCards.ELE
import FabCards.MON
import Fab.Invariant.Info
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabCards.SEA
meta import FabCards.ELE
meta import FabCards.MON
meta import Fab.Invariant.Info
meta import FabTest.CruSimulationFixtures

namespace FabTest.PrivateCardSelections

open Fab FabTest.CruSimulationFixtures

private def attack := FabCards.WTR.WTR_203_R
private def storedCard := FabCards.WTR.WTR_204_Y
private def drawCard := FabCards.WTR.WTR_205_B

private def board (card : CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨[attack, storedCard, drawCard, card]⟩, active := some payer
      turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((start.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 6 }

private def hiddenArsenal (s : GameState) (p : PlayerId) : Option (GameState × ObjId) := do
  let (s, id) ← placeCard s p .arsenal storedCard
  some (updateSingleObject s id (fun card => { card with faceDown := true }), id)

private def contains (s : GameState) (zone : Zone) (card : CardDef) : Bool :=
  (s.zone zone).any fun id => (s.cardDefOf? id).any (·.id == card.id)

private def chooseAndConfirm (s : GameState) (player : PlayerId) (id : ObjId) :
    Option (GameState × List Event) := do
  let selected ← runActions s [⟨.player player, .pickShuffleCard (some id)⟩]
  (step 64 selected ⟨.player player, .pickShuffleCard none⟩).toOption

private def resolveOnce (s : GameState) (chooser : PlayerId) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player chooser, .pickTrigger trigger.id⟩] ++ passBoth)

private def breakGround (card : CardDef) : Option Bool := do
  let (s, id) ← hiddenArsenal (board card) payer
  let (s, peek) ← placeCard s payer .deck drawCard
  let (s, held) ← placeInHand s payer card
  let attack ← runActions s (⟨.player payer, .playCard held⟩ :: passBoth)
  let waiting ← resolveOnce attack payer
  let .chooseShuffleCards _ _ actual _ _ _ :: _ := waiting.pending | none
  let .chooseShuffleCards _ _ masked _ _ _ :: _ := (view opponent waiting).pending | none
  let (accepted, events) ← chooseAndConfirm waiting payer id
  let skipped ← runActions waiting [⟨.player payer, .pickShuffleCard none⟩]
  return actual == [id] && masked.isEmpty && (view opponent waiting).selectionChoices.isEmpty &&
    contains accepted (.player payer .hand) drawCard && contains accepted (.player payer .deck) storedCard &&
    (accepted.zone (.player payer .arsenal)).isEmpty &&
    (skipped.zone (.player payer .arsenal)).contains id && (skipped.zone (.player payer .deck)) == [peek] &&
    !(events.any fun event => match event with | .revealed .. => true | _ => false)

#guard [FabCards.ELE.ELE_131_R, FabCards.ELE.ELE_132_Y, FabCards.ELE.ELE_133_B].all
  fun card => breakGround card == some true

private def crown (fromHand : Bool) : Option Bool := do
  let card := FabCards.UPR.UPR_182
  let (s, armor) ← placeCard (board card) opponent .head card
  let (s, inArsenal) ← hiddenArsenal s opponent
  let (s, inHand) ← placeInHand s opponent storedCard
  let (s, _) ← placeCard s opponent .deck drawCard
  let (s, source) ← placeInHand s payer attack
  let attacked ← runActions s (⟨.player payer, .playCard source⟩ :: (passBoth ++ passBoth))
  let defended ← runActions attacked [⟨.player opponent, .defendCard armor⟩, ⟨.player opponent, .defendDone⟩]
  let waiting ← resolveOnce defended opponent
  let (done, _) ← chooseAndConfirm waiting opponent (if fromHand then inHand else inArsenal)
  return contains done (.player opponent .hand) drawCard && contains done (.player opponent .deck) storedCard &&
    ((done.locate inHand == some (.player opponent .hand)) == !fromHand) &&
    ((done.locate inArsenal == some (.player opponent .arsenal)) == fromHand)

#guard crown true == some true
#guard crown false == some true

private def patch : Option Bool := do
  let card := FabCards.SEA.SEA_096
  let (s, armor) ← placeCard (board card) payer .head card
  let (s, id) ← hiddenArsenal s payer
  let waiting ← runActions s (⟨.player payer, .activateAbility armor 0 none⟩ :: passBoth)
  let (done, _) ← chooseAndConfirm waiting payer id
  return (step 64 waiting ⟨.player payer, .pickShuffleCard none⟩).isOk == false &&
    (done.zone (.player payer .arsenal)).isEmpty && (done.zone (.player payer .head)).isEmpty &&
    contains done (.player payer .hand) storedCard

#guard patch == some true

private def combinedPowerReveal : Option Bool := do
  let card := FabCards.MON.MON_247_B
  let four : CardDef :=
    { id := ⟨"test-private-four-power"⟩
      front := { name := "Four power", types := [.action], subtypes := [.attack], power := some 4 } }
  let five := { four with id := ⟨"test-private-five-power"⟩, front := { four.front with power := some 5 } }
  let initial := board card
  let seeded := { initial with cards := ⟨initial.cards.cards ++ [four, five]⟩ }
  let (s, source) ← placeInHand seeded payer card
  let (s, first) ← placeInHand s payer four
  let (s, second) ← placeInHand s payer four
  let (s, third) ← placeInHand s payer five
  let (s, extra) ← placeInHand s payer four
  let debuff : ContinuousEffect :=
    { id := s.nextTimestamp, source := extra, controller := payer, target := .obj extra
      op := .subPower 6, timestamp := ⟨s.nextTimestamp⟩ }
  let s := { s with activeEffects := [debuff], nextTimestamp := s.nextTimestamp + 1 }
  let selecting ← runActions s [⟨.player payer, .playCard source⟩, ⟨.player payer, .pickMay true⟩]
  let afterTwo ← runActions selecting [⟨.player payer, .pickShuffleCard (some first)⟩,
    ⟨.player payer, .pickShuffleCard (some second)⟩]
  let .chooseShuffleCards _ _ choices chosen _ (some own) :: _ := (view payer afterTwo).pending | none
  let .chooseShuffleCards _ _ masked maskedChosen _ (some rival) :: _ := (view opponent afterTwo).pending | none
  let afterExtra ← runActions afterTwo [⟨.player payer, .pickShuffleCard (some extra)⟩]
  let (paid, events) ← chooseAndConfirm afterExtra payer third
  let reveals := events.filter fun | .revealed .. => true | _ => false
  return choices == [extra, third] && chosen == [second, first] &&
    own.powerReveal.any (fun payment => payment.materials.length == 4 &&
      payment.materials.contains (extra, 0)) &&
    masked.isEmpty && maskedChosen.isEmpty && rival.powerReveal.isNone &&
    (view opponent afterTwo).selectionChoices.isEmpty &&
    legalActionsFor opponent afterTwo == [⟨.player opponent, .concede⟩] &&
    reveals == [.revealed payer first four.id, .revealed payer second four.id,
      .revealed payer extra four.id, .revealed payer third five.id] &&
    paid.zone (.player payer .hand) == afterTwo.zone (.player payer .hand)

#guard combinedPowerReveal == some true

end FabTest.PrivateCardSelections
