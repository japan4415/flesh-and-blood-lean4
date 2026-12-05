module

import FabCards.HNT
import FabCards.MPG
import FabCards.OMN
import FabCards.OUT
import FabCards.PEN
import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.MPG
meta import FabCards.OMN
meta import FabCards.OUT
meta import FabCards.PEN
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.PreparedAttackPayoffs

open Fab FabCards FabTest.CruSimulationFixtures

private def ordinary : CardDef :=
  { id := ⟨"fixture-prepared-attack"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack], power := some 4,
      defense := some 3, cost := some { actionPoints := 1, resources := 2 }, keywords := [.goAgain] } }

private def guardian : CardDef :=
  { ordinary with
    id := ⟨"fixture-prepared-guardian"⟩
    front := { ordinary.front with name := "Fixture Guardian attack", supertypes := [.class_ .guardian] } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards ++ [ordinary, guardian]⟩, turn := 8, phase := .actionPhase,
      active := some payer, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 8, resources := 12 }

private def own (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def play (s : GameState) (card : CardDef) : Option GameState := do
  let (s, held) ← placeInHand s payer card
  runActions s (own (.playCard held) :: passBoth)

private def hit (s : GameState) : Option GameState :=
  runActions s (passBoth ++ [other .defendDone] ++ passBoth ++ passBoth)

private def attackLink (s : GameState) : Option ChainLink := s.combat.bind CombatChain.activeLink?

private def silken : Option Bool := do
  let card := OUT.OUT_179
  let (s, shirt) ← placeCard (board [card]) payer .chest card
  let prepared ← runActions s (own (.activateAbility shirt 0) :: passBoth)
  let applied ← play prepared ordinary
  let first ← attackLink applied
  let dealt ← hit applied
  let ready ← runActions dealt passBoth
  let later ← play ready ordinary
  let second ← attackLink later
  return card.front.wfBool && prepared.locate shirt == none &&
    linkAttackPower applied first == 3 && (applied.poolOf payer).resources == 11 &&
    linkAttackPower later second == 4 && (later.poolOf payer).resources == 9

#guard silken == some true

private def blessing : Option Bool := do
  let card := HNT.HNT_163_R
  let (s, aura) ← placeCard (board [card]) payer .permanent card
  let (start, _) ← (advance 64 { s with pending := [.startPhaseWork payer, .actionPhaseStart payer] } []).toOption
  let [trigger] := start.pendingTriggers | none
  let prepared ← runActions start [own (.pickTriggerStart payer), own (.pickTrigger trigger.id)]
  let applied ← play prepared ordinary
  let first ← attackLink applied
  let dealt ← hit applied
  let ready ← runActions dealt passBoth
  let later ← play ready ordinary
  let second ← attackLink later
  return card.front.wfBool && prepared.locate aura == none &&
    linkAttackPower applied first == 7 && applied.linkHasSupertype first (.talent .draconic) &&
    linkAttackPower later second == 4 && !later.linkHasSupertype second (.talent .draconic)

#guard blessing == some true

private def hoof (arsenal : Bool) : Option Bool := do
  let card := MPG.MPG_008
  let (s, boots) ← placeCard (board [card]) payer .legs card
  let prepared ← runActions s (own (.activateAbility boots 0) :: passBoth)
  let (s, cardId) ← placeCard prepared payer (if arsenal then .arsenal else .hand) guardian
  let attacking ← runActions s (own (.playCard cardId) :: passBoth)
  let link ← attackLink attacking
  return card.front.wfBool && prepared.locate boots == none && linkHasKeyword attacking link .dominate == arsenal

#guard [false, true].all fun arsenal => hoof arsenal == some true

private def cutoff (card : CardDef) (threshold existing : Nat) : Option Bool := do
  let sword := WTR.WTR_115
  let (s, target) ← placeCard (board [card, sword]) payer .weapon sword
  let (s, action) ← placeInHand s payer card
  let s := updateSingleObject s target (fun obj => { obj with plusPowerCounters := existing })
  let prompted ← runActions s [own (.playCard action)]
  let prepared ← runActions prompted (own (.pickWeaponTarget target) :: passBoth)
  let attacking ← runActions prepared (own (.attackWeapon target) :: passBoth)
  let link ← attackLink attacking
  return card.front.wfBool && (prepared.obj? target).any (fun obj => obj.plusPowerCounters == existing + 1) &&
    linkHasKeyword attacking link .dominate == (existing + 1 >= threshold)

#guard [(PEN.PEN_054_R, 1), (PEN.PEN_055_Y, 2), (PEN.PEN_056_B, 3)].all fun (card, minimum) =>
  (List.range 4).all fun existing => cutoff card minimum existing == some true

private def goldTip (publicArrow : Bool) (yellow : Bool) : Option Bool := do
  let card := SEA.SEA_088_Y
  let arrow : CardDef :=
    { ordinary with
      id := ⟨"fixture-prepared-arrow"⟩
      front := { ordinary.front with
        name := "Fixture arrow", subtypes := [.attack, .arrow], color := some (if yellow then .yellow else .blue) } }
  let gold := DYN.DYN_243
  let bow := ARC.ARC_040
  let (s, _) ← placeCard (board [card, arrow, gold, bow]) payer .weapon bow
  let (s, inArsenal) ← placeCard s payer .arsenal arrow
  let s := updateSingleObject s inArsenal (fun obj => { obj with faceDown := !publicArrow })
  let prepared ← play s card
  let tokens := (prepared.zone (.player payer .permanent)).countP fun id =>
    (prepared.cardDefOf? id).any (·.id == gold.id)
  let s := updateSingleObject prepared inArsenal (fun obj => { obj with faceDown := false })
  let attacking ← runActions s (own (.playCard inArsenal) :: passBoth)
  let link ← attackLink attacking
  return card.front.wfBool && tokens == (if publicArrow && yellow then 1 else 0) && linkAttackPower attacking link == 7

#guard [false, true].all fun publicArrow =>
  [false, true].all fun yellow => goldTip publicArrow yellow == some true

private def leech (card : CardDef) : Option Bool := do
  let aura := WTR.WTR_075
  let (s, buried) ← placeCard (board [card, aura]) payer .graveyard ordinary
  let s := createTokens s opponent aura.id 1
  let [token] := s.zone (.player opponent .permanent) | none
  let prepared ← play s card
  let attacking ← play prepared ordinary
  let link ← attackLink attacking
  let dealt ← hit attacking
  let rewarded ← resolveSingleTrigger dealt
  let memory := card.id == OMN.OMN_091_R.id
  let renown := card.id == OMN.OMN_092_R.id
  let vitality := card.id == OMN.OMN_093_R.id
  let done ← if memory then
      runActions rewarded [own (.pickShuffleCard (some buried)), own (.pickShuffleCard none)]
    else some rewarded
  return card.front.wfBool && linkAttackPower attacking link == 7 &&
    (done.zone (.player payer .deck)).length == (if memory then 1 else 0) &&
    (done.locate token == none) == renown && done.lifeOf payer == (if vitality then 31 else 30)

#guard [OMN.OMN_091_R, OMN.OMN_092_R, OMN.OMN_093_R].all fun card => leech card == some true

end FabTest.PreparedAttackPayoffs
