module

import FabCards.IAR
import FabCards.MPA
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabCards.MPA
meta import FabTest.CruSimulationFixtures

namespace FabTest.ChosenBanishSimulations

open Fab FabTest.CruSimulationFixtures

private def gate := FabCards.IAR.IAR_222
private def ordinary := FabCards.WTR.WTR_203_R
private def silver := FabCards.EVR.EVR_195

private def shadow : CardDef :=
  { id := ⟨"shadow-selection-fixture"⟩
    front := { name := "Shadow selection fixture", types := [.action], subtypes := [.attack],
               supertypes := [.talent .shadow], power := some 6 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨gate :: silver :: shadow :: ordinary :: cards⟩, active := some payer, turn := 4
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 8, actionPoints := 1 }

private def onAttackSelection (card : CardDef) (reward : Nat) : Option Bool := do
  let (s, matching) ← placeInHand (board [card]) payer shadow
  let (s, other) ← placeInHand s payer ordinary
  let (s, opponentCard) ← placeInHand s opponent shadow
  let (s, attacker) ← placeInHand s payer card
  let attack ← runActions s (⟨.player payer, .playCard attacker⟩ :: passBoth)
  let [trigger] ← some attack.pendingTriggers | none
  let choosing ← runActions attack ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let choose (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let declined ← runActions choosing [choose none]
  let (picked, events) ← (step 64 (← runActions choosing [choose matching]) (choose none)).toOption
  let nonShadow ← runActions choosing [choose other, choose none]
  let [banished] ← some (picked.zone (.player payer .banished)) | none
  let [wrongColor] ← some (nonShadow.zone (.player payer .banished)) | none
  let checkRewards (state : GameState) (eligible : Bool) : Bool :=
    (state.combat.bind CombatChain.activeLink?).any fun link =>
      linkHasKeyword state link .goAgain == (eligible && reward == 0) &&
      linkAttackPower state link == (card.front.power.getD 0).toNat + (if eligible && reward == 1 then 2 else 0) &&
      controlledPermanentCount state payer gate.id == (if eligible && reward == 2 then 1 else 0)
  return (legalActions choosing).contains (choose matching) &&
    !(legalActions choosing).contains (choose (some opponentCard)) &&
    (picked.cardDefOf? banished).any (·.id == shadow.id) &&
    (nonShadow.cardDefOf? wrongColor).any (·.id == ordinary.id) &&
    events.contains (.banished payer banished false (some payer)) &&
    picked.banishedSixPowerThisTurn.contains payer && !nonShadow.banishedSixPowerThisTurn.contains payer &&
    (declined.zone (.player payer .banished)).isEmpty && (declined.zone (.player payer .hand)).length == 2 &&
    checkRewards picked true && checkRewards nonShadow false && checkRewards declined false

#guard [
  ([FabCards.IAR.IAR_194_R, FabCards.IAR.IAR_195_Y, FabCards.IAR.IAR_196_B], 0),
  ([FabCards.IAR.IAR_197_R, FabCards.IAR.IAR_198_Y, FabCards.IAR.IAR_199_B], 1),
  ([FabCards.IAR.IAR_200_R, FabCards.IAR.IAR_201_Y, FabCards.IAR.IAR_202_B], 2)].all
  fun (cards, reward) => cards.all fun card => onAttackSelection card reward == some true

private def compulsoryChoice (zone : ZoneRef) (occupied : Bool) : Option Bool := do
  let kind := if zone == .hand then ZoneKind.hand else .arsenal
  let (s, own) ← placeCard (board []) payer kind shadow
  let (s, opposing) ← if occupied then placeCard s opponent kind ordinary else some (s, ⟨0⟩)
  let effect := Effect.banishChosen (.seated opponent) zone false .any .nop .nop
  let (waiting, _) ← (advance 64 { s with pending := [.run payer ⟨0⟩ false [] [effect]] } []).toOption
  if !occupied then return waiting.pending.isEmpty
  let select (player : PlayerId) (id : Option ObjId) : Action := ⟨.player player, .pickShuffleCard id⟩
  let picked ← runActions waiting [select opponent opposing]
  let (done, events) ← (step 64 picked (select opponent none)).toOption
  let [card] ← some (done.zone (.player opponent .banished)) | none
  return !(legalActions waiting).contains (select opponent none) &&
    !(legalActions waiting).contains (select payer opposing) &&
    !(legalActions waiting).contains (select opponent own) &&
    events.contains (.banished opponent card false (some payer)) &&
    done.locate own == some (.player payer kind)

#guard [ZoneRef.hand, ZoneRef.arsenal].all fun zone =>
  compulsoryChoice zone true == some true && compulsoryChoice zone false == some true

private def pinpoint (eligible : Bool) : Option Bool := do
  let card := FabCards.MPA.MPA_055_B
  let (s, victim) ← placeCard (board [card]) opponent .deck ordinary
  let (s, attack) ← placeInHand s payer ordinary
  let (s, reaction) ← placeInHand s payer card
  let defending ← runActions s (⟨.player payer, .playCard attack⟩ :: (passBoth ++ passBoth))
  let priority ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let choosing ← runActions priority (⟨.player payer, .playCard reaction⟩ :: passBoth)
  let name := if eligible then ordinary.front.name else shadow.front.name
  let .chooseModal controller _ _ _ modes _ :: _ := choosing.pending | none
  let index ← modes.findIdx? fun
    | .prim (.banishNamedDeckTop _ _ (some choice)) => choice == name
    | _ => false
  let (finished, events) ← (step 64 choosing ⟨.player payer, .pickMode index⟩).toOption
  return controller == payer && events.contains (.revealed opponent victim ordinary.id) &&
    (finished.zone (.player opponent .banished)).length == (if eligible then 1 else 0) &&
    controlledPermanentCount finished payer silver.id == (if eligible then 1 else 0)

#guard [true, false].all fun eligible => pinpoint eligible == some true

end FabTest.ChosenBanishSimulations
