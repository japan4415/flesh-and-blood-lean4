module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.HuntedMarkHistory

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef :=
  { id := ⟨"Marked history attack"⟩
    front := {
      name := "Marked history attack", types := [.action], subtypes := [.attack]
      power := some 7, defense := some 2, cost := some { actionPoints := 1 } } }

private def filler : CardDef :=
  { id := ⟨"Marked history deck filler"⟩, front := { name := "Marked history deck filler", types := [.action] } }

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[attack, card, filler, HNT.HNT_244]⟩, active := some payer
    turn := 3, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def enterAttack (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (act (.playCard id) :: passBoth ++ passBoth)

private def pursuit (prior premarked : Bool) : Option Bool := do
  let card := HNT.HNT_229_B
  let (s, fromHand) ← placeInHand (board card) payer card
  let (s, fillerId) ← placeCard s payer .deck filler
  let (s, ready) ← placeInHand s payer attack
  let previous ← if prior then do
      let attacking ← enterAttack s ready
      runActions attacking (defend .defendDone :: passBoth ++ passBoth)
    else some s
  let closed := if prior then (closeCombatChainStep previous).1 else previous
  let premarkedState := if premarked then markPlayer closed opponent else closed
  let done ← runActions premarkedState ([act (.playCard fromHand), act (.pickHeroTarget opponent)] ++ passBoth)
  let deck := done.zone (.player payer .deck)
  let bottomMatches := deck.getLast?.any fun id => (done.cardDefOf? id).any (·.id == card.id)
  let discarded := (done.zone (.player payer .graveyard)).any fun id =>
    (done.cardDefOf? id).any (·.id == card.id)
  return card.wfBool && isPlayerMarked done opponent && !(isPlayerMarked done payer) &&
    closed.heroAttacksThisTurn.contains (payer, opponent) == prior &&
    deck.head? == some fillerId && bottomMatches == prior && discarded == !prior &&
    (done.poolOf payer).actionPoints == (if prior then 2 else 3)

#guard [false, true].all fun prior => [false, true].all fun premarked => pursuit prior premarked == some true

private def layLow (markAttackerBefore markAttackerAfter markDefenderAfter : Bool) : Option Bool := do
  let card := HNT.HNT_236_Y
  let (s, first) ← placeInHand (board card) payer attack
  let (s, second) ← placeInHand s payer attack
  let (s, reaction) ← placeInHand s opponent card
  let s := if markAttackerBefore then markPlayer s payer else s
  let attacking ← enterAttack s first
  let priority ← runActions attacking (defend .defendDone :: passBoth ++ [act .pass])
  let play := defend (.playCard reaction)
  let markedDefender := markPlayer priority opponent
  let challenged ← runActions priority [play]
  let challenged := if markAttackerAfter then markPlayer challenged payer else challenged
  let challenged := if markDefenderAfter then markPlayer challenged opponent else challenged
  let keeping ← runActions challenged passBoth.reverse
  let link ← keeping.combat.bind CombatChain.activeLink?
  let joins := link.defending.any fun id => (keeping.cardDefOf? id).any (·.id == card.id)
  let before := activeAttackPower? keeping
  let finished ← runActions keeping passBoth
  let later ← enterAttack (closeCombatChainStep finished).1 second
  let penalty := markAttackerAfter || markAttackerBefore
  return card.wfBool && (legalActions priority).contains play && !(legalActions markedDefender).contains play &&
    joins && before == some 7 && activeAttackPower? later == some (if penalty then 6 else 7)

#guard [false, true].all fun before => [false, true].all fun after => [false, true].all fun marked =>
  layLow before after marked == some true

#guard HNT.HNT_244.wfBool && HNT.HNT_244.front.hasType .placeholder &&
  !(knownCardNames (board HNT.HNT_236_Y)).contains "Marked"

end FabTest.HuntedMarkHistory
