module

import FabCards.DTD
import FabCards.MST
import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.MST
meta import FabCards.HNT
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

private def vortex (startsBanished hasOpponentArsenal : Bool) : Option Bool := do
  let card := DTD.DTD_171
  let (s, ours) ← placeCard (fixture [card]) payer .arsenal action
  let (s, ourHand) ← placeInHand s payer attack
  let (s, theirHand) ← placeInHand s opponent attack
  let (s, theirs) ← if hasOpponentArsenal then
    (placeCard s opponent .arsenal block).map (fun (board, id) => (board, some id))
    else some (s, none)
  let chosen ← cast s card (if startsBanished then .banished else .hand)
  let .chooseShuffleCards _ 1 [candidate] [] false _ :: _ := chosen.pending | none
  let afterFirst ← runActions chosen [act (.pickShuffleCard (some ours)), act (.pickShuffleCard none)]
  let finished ← match theirs with
    | some id => runActions afterFirst [other (.pickShuffleCard (some id)), other (.pickShuffleCard none)]
    | none => some afterFirst
  return candidate == ours &&
    (chosen.poolOf payer).resources == (if startsBanished then 14 else 12) &&
    (if hasOpponentArsenal then
      afterFirst.locate ours == some (.player payer .arsenal) &&
        (afterFirst.zone (.player payer .banished)).isEmpty
      else true) &&
    (finished.locate ours).isNone && theirs.all (fun id => (finished.locate id).isNone) &&
    finished.locate ourHand == some (.player payer .hand) &&
    finished.locate theirHand == some (.player opponent .hand) &&
    (finished.zone (.player payer .banished)).length == 1 &&
    (finished.zone (.player opponent .banished)).length == (if hasOpponentArsenal then 1 else 0)

#guard [false, true].all fun origin => [false, true].all fun both => vortex origin both == some true

private def cull : Option Bool := do
  let card := HNT.HNT_259_R
  let offTurn := { fixture [card] with active := some opponent }
  let (s, ours) ← placeInHand offTurn payer action
  let (s, theirs) ← placeInHand s opponent block
  let (s, id) ← placeCard s payer .banished card
  let s := s.loseLife opponent 1
  let pay ← runActions s [act (.playCard id true)]
  let passes := if (legalActions pay).contains (act .pass) then passBoth else passBoth.reverse
  let choosing ← runActions pay passes
  let .chooseShuffleCards first 1 [firstCard] [] false _ :: _ := choosing.pending | none
  let afterFirst ← runActions choosing [act (.pickShuffleCard (some ours)), act (.pickShuffleCard none)]
  let .chooseShuffleCards second 1 [secondCard] [] false _ :: _ := afterFirst.pending | none
  let selected ← runActions afterFirst [other (.pickShuffleCard (some theirs))]
  let (finished, events) ← (step 64 selected (other (.pickShuffleCard none))).toOption
  let banishers := events.filterMap fun
    | .banished _ _ false player => player
    | _ => none
  return first == payer && firstCard == ours && second == opponent && secondCard == theirs &&
    afterFirst.locate ours == some (.player payer .hand) &&
    afterFirst.locate theirs == some (.player opponent .hand) &&
    banishers == [payer, opponent] && (finished.locate ours).isNone && (finished.locate theirs).isNone

#guard cull == some true

private def oblivion (count : Nat) : Option Bool := do
  let card := DTD.DTD_142_B
  let (s, id) ← placeInHand (fixture [card, DTD.DTD_193]) payer card
  let ready := createTokens s payer rune.id count
  if count != 6 then
    return !(legalActions ready).contains (act (.playCard id))
  let played ← runActions ready (act (.playCard id) :: passBoth)
  return countToken played DTD.DTD_193 == 1 && countToken played rune == 6

#guard [5, 6, 7].all fun count => oblivion count == some true

private def nasreth (light : Bool) : Option Bool := do
  let token := DTD.DTD_193
  let soulCard := { block with
    id := ⟨"fixture-nasreth-soul"⟩
    front := { block.front with supertypes := if light then [.talent .light] else [] } }
  let s := createTokens (fixture [token, soulCard]) payer token.id 1
  let [source] := s.zone (.player payer .permanent) | none
  let (s, soul) ← placeCard s opponent .soul soulCard
  let ready := updateSingleObject s soul fun obj => { obj with faceDown := false }
  let swing := act (.activateAbility source 0)
  let attacking ← runActions ready (swing :: passBoth ++ passBoth)
  let hit ← runActions attacking (other .defendDone :: passBoth ++ passBoth)
  let choosing ← resolveSingleTrigger hit
  let .chooseShuffleCards chooser 1 [candidate] [] false _ :: _ := choosing.pending | none
  let selected ← runActions choosing [act (.pickShuffleCard (some soul)), act (.pickShuffleCard none)]
  let finished ← runActions selected (passBoth ++ passBoth)
  return chooser == payer && candidate == soul && (finished.locate soul).isNone &&
    finished.lifeOf opponent == 24 && finished.lifeOf payer == (if light then 31 else 30) &&
    !(legalActions finished).contains swing

#guard [false, true].all fun light => nasreth light == some true

end FabTest.ShadowRuneGateSimulations
