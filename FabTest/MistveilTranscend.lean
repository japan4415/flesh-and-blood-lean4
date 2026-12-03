module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.MistveilTranscend

open Fab FabCards FabTest.CruSimulationFixtures

private def strike : CardDef :=
  { id := ⟨"fixture-transcend-strike"⟩
    front := {
      name := "Fixture transcend strike", types := [.action], subtypes := [.attack]
      cost := some { actionPoints := 1 }, power := some 8, defense := some 2 } }

private def starter : CardDef :=
  { id := ⟨"fixture-transcend-starter"⟩
    front := { name := "Fixture transcend starter", types := [.instant], color := some .blue, pitch := some 3 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [starter, strike]⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 10 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def otherBlue (s : GameState) (used : Bool) : Option GameState := do
  if !used then return s
  let (s, card) ← placeInHand s payer starter
  runActions s (act (.playCard card) :: passBoth)

private def hasChi (s : GameState) (card : CardDef) : Bool :=
  (s.zone (.player payer .hand)).any fun id =>
    (s.cardDefOf? id).any (·.id == card.id) && (s.objectFace? id).any (·.hasSubtype .chi)

private def changeAttack (modifier : CardDef) (expected : Nat) (goAgain blue : Bool) : Option Bool := do
  let s ← otherBlue (board [modifier]) blue
  let (s, held) ← placeInHand s payer modifier
  let (s, attack) ← placeInHand s payer strike
  let started ← runActions s (act (.playCard attack) :: passBoth)
  let current ← started.combat.bind CombatChain.activeLink?
  let target ← current.attack
  let resolved ← runActions started ([act (.playCard held), act (.pickObjectTarget target)] ++ passBoth)
  let link ← resolved.combat.bind CombatChain.activeLink?
  return modifier.front.wfBool && linkAttackPower resolved link == expected &&
    linkHasKeyword resolved link .goAgain == goAgain &&
    hasChi resolved modifier == blue && resolved.transcendedThisTurn.contains payer == blue

#guard [(MST.MST_095_B, 7, false), (MST.MST_098_B, 8, true), (MST.MST_102_B, 9, false)].all
  fun (card, power, goAgain) => changeAttack card power goAgain false == some true &&
    changeAttack card power goAgain true == some true

private def graveyard (banishes keepsTarget blue : Bool) : Option Bool := do
  let modifier := if banishes then MST.MST_097_B else MST.MST_099_B
  let owner := if banishes then opponent else payer
  let s ← otherBlue (board [modifier]) blue
  let (s, held) ← placeInHand s payer modifier
  let (s, ineligible) ← placeCard s (if banishes then payer else opponent) .graveyard strike
  let (s, otherIneligible) ← placeCard s owner .graveyard starter
  let (s, target) ← placeCard s owner .graveyard strike
  let choosing ← runActions s [act (.playCard held)]
  let .choosePlayObject _ _ _ _ _ candidates :: _ := choosing.pending | none
  let declared ← runActions choosing [act (.pickObjectTarget target)]
  let ready ← if keepsTarget then some declared else (moveObj declared target (.player owner .hand) .top false).map Prod.fst
  let resolved ← runActions ready passBoth
  let destination : ZoneKind := if banishes then .banished else .deck
  return modifier.front.wfBool && !candidates.contains ineligible &&
    candidates.contains otherIneligible == banishes &&
    (resolved.locate target).isNone &&
    (resolved.zone (.player owner destination)).length == (if keepsTarget then 1 else 0) &&
    hasChi resolved modifier == (blue && keepsTarget)

#guard [true, false].all fun banishes => [true, false].all fun keepsTarget =>
  [true, false].all fun blue => graveyard banishes keepsTarget blue == some true

private def emissary (card : CardDef) (accept goes : Bool) : Option Bool := do
  let (s, retained) ← placeInHand (board [card]) payer strike
  let (s, held) ← placeInHand s payer card
  let entered ← runActions s (act (.playCard held) :: passBoth)
  let offered ← resolveSingleTrigger entered
  let actions := [act (.pickMay accept)] ++ if accept then [act (.handToDeckPick retained)] else []
  let resolved ← runActions offered actions
  let link ← resolved.combat.bind CombatChain.activeLink?
  return card.front.wfBool && linkAttackPower resolved link == (if accept && !goes then 6 else 4) &&
    linkHasKeyword resolved link .goAgain == (accept && goes) &&
    (resolved.zone (.player payer .deck)).length == (if accept then 1 else 0)

#guard [true, false].all fun yes =>
  emissary MST.MST_198_R yes false == some true && emissary MST.MST_199_R yes true == some true

private def bastion (card : CardDef) (alone : Bool) : Option Bool := do
  let (s, attack) ← placeInHand (board [card]) payer strike
  let (s, defender) ← placeInHand s opponent card
  let (s, extra) ← placeInHand s opponent strike
  let defending ← runActions s (act (.playCard attack) :: passBoth ++ passBoth)
  let selected ← runActions defending ([other (.defendCard defender)] ++ if alone then [] else [other (.defendCard extra)])
  let declared ← runActions selected [other .defendDone]
  let guarded ← if alone then resolveSingleTrigger declared else some declared
  let dealt ← runActions guarded (passBoth ++ passBoth)
  return card.front.wfBool && declared.pendingTriggers.length == (if alone then 1 else 0) &&
    dealt.lifeOf opponent == (if alone then 25 else 26)

#guard [MST.MST_203_R, MST.MST_204_Y, MST.MST_205_B].all fun card =>
  bastion card false == some true && bastion card true == some true

end FabTest.MistveilTranscend
