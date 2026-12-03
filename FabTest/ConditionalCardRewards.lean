module

import FabCards.MPG
import FabCards.MST
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabCards.MST
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.ConditionalCardRewards

open Fab FabCards FabTest.CruSimulationFixtures

private def aura : CardDef :=
  { id := ⟨"fixture-other-illusionist-aura"⟩
    front := { name := "Fixture other aura", subtypes := [.aura], supertypes := [.class_ .illusionist] } }

private def sample (color : ColorStrip) (cardType : CardType) (attacks : Bool := false) : CardDef :=
  { id := ⟨"fixture-colored-action-" ++ reprStr (color, cardType, attacks)⟩
    front := { name := "Fixture colored card", types := [cardType], color := some color
               subtypes := if attacks then [.attack] else []
               power := if attacks then some 2 else none
               cost := some { actionPoints := if cardType == .action then 1 else 0 } } }

private def blocker (defense : Int) : CardDef :=
  { id := ⟨"fixture-crush-defense-" ++ reprStr defense⟩
    front := { name := "Fixture crush defense", types := [.block], defense := some defense } }

private def initial (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turnOrder := [payer, opponent]
    turn := 6, phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 7 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def resolve (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (act (.playCard id) :: passBoth)

private def crush (card : CardDef) (damage : Nat) : Option Bool := do
  let defense := blocker ((card.front.power.getD 0) - Int.ofNat damage)
  let topCard := sample .blue .action
  let (s, top) ← placeCard (initial [card, topCard, defense]) opponent .deck topCard
  let (s, block) ← placeInHand s opponent defense
  let (s, played) ← placeInHand s payer card
  let opened ← runActions s (act (.playCard played) :: passBoth ++ passBoth)
  let hit ← runActions opened ([other (.defendCard block), other .defendDone] ++ passBoth ++ passBoth)
  let done ← if damage >= 4 then resolveSingleTrigger hit else some hit
  return card.front.wfBool && hit.lifeOf opponent == 40 - Int.ofNat damage &&
    hit.pendingTriggers.length == (if damage >= 4 then 1 else 0) &&
    done.zone (.player opponent .deck) == (if damage >= 4 then [] else [top]) &&
    ((done.zone (.player opponent .graveyard)).any (fun id => (done.cardDefOf? id).any (·.id == topCard.id))) ==
      (damage >= 4)

#guard [MPG.MPG_079_R, MPG.MPG_080_Y, MPG.MPG_081_B].all fun card =>
  crush card 3 == some true && crush card 4 == some true

private def fasting (card : CardDef) (attacks : Bool) : Option Bool := do
  let color ← card.front.color
  let wrongColor := if color == .yellow then ColorStrip.red else .yellow
  let instant := sample color .instant
  let wrong := sample wrongColor .action
  let matching := sample color .action attacks
  let (s, source) ← placeInHand (initial [card, instant, wrong, matching]) payer card
  let (s, skipInstant) ← placeInHand s payer instant
  let (s, skipColor) ← placeInHand s payer wrong
  let (s, chosen) ← placeInHand s payer matching
  let ready ← resolve s source
  let later ← resolve ready skipInstant
  let waiting ← resolve later skipColor
  let result ← if attacks then runActions waiting (act (.playCard chosen) :: passBoth ++ passBoth)
    else resolve waiting chosen
  let used := if attacks then (result.combat.bind CombatChain.activeLink?).any (fun link =>
        linkHasKeyword result link .goAgain)
      else (result.poolOf payer).actionPoints == (waiting.poolOf payer).actionPoints
  return card.front.wfBool && used && ready.activeEffects.length == 1 &&
    later.activeEffects == ready.activeEffects && waiting.activeEffects == ready.activeEffects &&
    result.activeEffects.isEmpty

#guard [PEN.PEN_198_R, PEN.PEN_199_Y, PEN.PEN_200_B, MST.MST_094_B].all fun card =>
  fasting card false == some true && fasting card true == some true

private def determined (card : CardDef) (count : Nat) (removeOther : Bool) : Option Bool := do
  let (s, existing) ← placeCard (initial [card, aura]) payer .permanent aura
  let (s, played) ← placeInHand s payer card
  let entered ← resolve s played
  let prepared := if removeOther then (destroyManyObjs entered [existing]).1 else entered
  let result ← resolveSingleTrigger prepared
  let source ← (result.zone (.player payer .permanent)).find? (fun id => (result.cardDefOf? id).any (·.id == card.id))
  return card.front.wfBool && (result.obj? source).any (fun obj =>
    obj.counterCount .plusOnePower == if removeOther then count else 0)

#guard [(MST.MST_146_R, 3), (MST.MST_147_Y, 2), (MST.MST_148_B, 1)].all fun (card, count) =>
  determined card count false == some true && determined card count true == some true

end FabTest.ConditionalCardRewards
