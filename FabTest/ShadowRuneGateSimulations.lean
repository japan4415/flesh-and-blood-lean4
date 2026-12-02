module

import FabCards.DTD
import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.ShadowRuneGateSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def rune := { ARC.runechantToken with front := { ARC.runechantToken.front with abilities := [] } }

private def attack : CardDef :=
  { id := ⟨"fixture-rune-gate-attack"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack], power := some 4
      cost := some { actionPoints := 1, resources := 1 } } }

private def gated : CardDef :=
  { attack with
    id := ⟨"fixture-optional-rune-gate"⟩
    front := { attack.front with
      keywords := [.runeGate], abilities := [.static_ none .self_ .playableFromBanished] } }

private def action : CardDef :=
  { id := ⟨"fixture-eloquence-action"⟩
    front := { name := "Fixture action", types := [.action], cost := some { actionPoints := 1 } } }

private def block : CardDef :=
  { id := ⟨"fixture-eulogy-defense"⟩
    front := { name := "Fixture block", types := [.block], defense := some 8 } }

private def fixture (cards : List CardDef) : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[rune, DTD.DTD_233, attack, gated, action, block] ++ cards⟩,
    active := some payer, turn := 8, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((state.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 9, resources := 15 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def countToken (s : GameState) (token : CardDef) : Nat :=
  (s.zone (.player payer .permanent)).countP fun id => (s.cardDefOf? id).any (·.id == token.id)

private def cast (s : GameState) (card : CardDef) (origin : ZoneKind := .hand) : Option GameState := do
  let (s, id) ← placeCard s payer origin card
  runActions s (act (.playCard id) :: passBoth)

private def canRespond (card token : CardDef) (origin : ZoneKind) (loser : PlayerId) : Option Bool := do
  let offTurn := { fixture [card] with active := some opponent }
  let (s, id) ← placeCard offTurn payer origin card
  let s := s.setPool payer { resources := 15 }
  let normal := act (.playCard id)
  let fast := act (.playCard id true)
  let damaged := s.loseLife loser 1
  let played ← runActions damaged [fast]
  let passes := if (legalActions played).contains (act .pass) then passBoth else passBoth.reverse
  let finished ← runActions played passes
  return !(legalActions s).contains normal && !(legalActions s).contains fast &&
    (legalActions damaged).contains fast && !(legalActions damaged).contains normal &&
    (finished.poolOf payer).actionPoints == 0 && countToken finished token == 1

#guard [(DTD.DTD_140_R, rune), (DTD.DTD_141_R, DTD.DTD_233)].all fun (card, token) =>
  [ZoneKind.hand, .arsenal, .banished].all fun origin => [payer, opponent].all fun loser =>
    canRespond card token origin loser == some true

private def attackAndClose (s : GameState) (card : CardDef) (origin : ZoneKind)
    (useGate : Option Bool := none) : Option (GameState × ChainLink) := do
  let (s, id) ← placeCard s payer origin card
  let opts := useGate.toList.map (fun yes => act (.pickMay yes))
  let attacking ← runActions s (act (.playCard id) :: opts ++ passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let finished ← runActions attacking ([other .defendDone] ++ passBoth ++ passBoth ++ passBoth ++ passBoth)
  return (finished, link)

private def gatePower (card : CardDef) (power : Nat) (startsBanished createsRune : Bool) : Option Bool := do
  let start := fixture [card]
  let start := if createsRune then start else createTokens start payer rune.id 1
  let setup ← cast start card (if startsBanished then .banished else .hand)
  let (ordinary, first) ← attackAndClose setup attack .hand
  let (paid, regular) ← attackAndClose ordinary gated .banished (some false)
  let (usingGate, powered) ← attackAndClose paid gated .banished (some true)
  let (next, after) ← attackAndClose usingGate gated .banished (some true)
  return countToken setup rune == 1 &&
    linkAttackPower ordinary first == 4 && linkAttackPower paid regular == 4 && !regular.runeGated &&
    linkAttackPower usingGate powered == 4 + power && powered.runeGated &&
    linkAttackPower next after == 4 && after.runeGated &&
    (paid.poolOf payer).resources == (usingGate.poolOf payer).resources

#guard [(DTD.DTD_149_R, 3), (DTD.DTD_150_Y, 2), (DTD.DTD_151_B, 1)].all fun (card, power) =>
  gatePower card power false true == some true

#guard [(DTD.DTD_161_R, 5), (DTD.DTD_162_Y, 4), (DTD.DTD_163_B, 3)].all fun (card, power) =>
  [false, true].all fun banished => gatePower card power banished false == some true

private def eloquence : Option Bool := do
  let start := createTokens (fixture []) payer DTD.DTD_233.id 1
  let (s, _) ← attackAndClose start attack .hand
  let (s, source) ← placeInHand s payer action
  let paid ← runActions s [act (.playCard source)]
  let ready ← resolveSingleTrigger paid
  let done ← runActions ready passBoth
  let next ← cast done action
  return countToken s DTD.DTD_233 == 1 && countToken done DTD.DTD_233 == 0 &&
    (done.poolOf payer).actionPoints == (s.poolOf payer).actionPoints &&
    (next.poolOf payer).actionPoints + 1 == (done.poolOf payer).actionPoints

#guard eloquence == some true

private def eulogy (priorLifeLoss blocked : Bool) : Option Bool := do
  let card := MST.MST_237_R
  let start := fixture [card]
  let s := if priorLifeLoss then start.loseLife payer 1 else start
  let (s, defender) ← placeCard s opponent .hand block
  let (s, id) ← placeInHand s payer card
  let attacking ← runActions s (act (.playCard id) :: passBoth ++ passBoth)
  let defense := if blocked then [other (.defendCard defender)] else []
  let closing ← runActions attacking (defense ++ [other .defendDone] ++ passBoth ++ passBoth ++ passBoth ++ passBoth)
  let grants := priorLifeLoss || !blocked
  let done ← if grants then resolveSingleTrigger closing else some closing
  return countToken done DTD.DTD_233 == (if grants then 1 else 0)

#guard [false, true].all fun prior => [false, true].all fun blocked =>
  eulogy prior blocked == some true

end FabTest.ShadowRuneGateSimulations
