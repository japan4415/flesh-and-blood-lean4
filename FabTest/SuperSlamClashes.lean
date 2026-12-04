module

import FabCards.SUP
import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.SuperSlamClashes

open Fab FabCards FabCards.SUP FabTest.CruSimulationFixtures

private def hero : CardDef :=
  { id := ⟨"Clash fixture hero"⟩, front := { name := "Clash fixture hero", types := [.hero] } }

private def attack (name : String) (power : Int) : CardDef := {
  id := ⟨name⟩, front := { name, types := [.action], subtypes := [.attack], power := some power } }

private def low := attack "Clash fixture weak" 1
private def even := attack "Clash fixture equal" 5
private def high := attack "Clash fixture strong" 7
private def prize := TCC.TCC_105

private def board (defendingHero : CardDef := hero) : Option (GameState × ObjId) := do
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[hero, defendingHero, low, even, high, prize, SUP_087_B, SUP_093_B, HVY.HVY_051]⟩
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  let (s, _) ← placeCard ((initial.setLife payer 20).setLife opponent 20) payer .hero hero
  placeCard s opponent .hero defendingHero

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩
private def clash (s : GameState) :
    Option (GameState × List Event) :=
  let effect := Effect.prim (.clash (.seated opponent) (.winnerToken prize.id))
  (advance 64 { s with pending := [
    .run payer ⟨0⟩ false [] [effect], .flushTriggers, .priority payer 0] } []).toOption

private def switcheroo (installerWins : Bool) : Option Bool := do
  let (s, target) ← board
  let (s, source) ← placeInHand s payer SUP_087_B
  let (s, own) ← placeCard s payer .deck (if installerWins then low else high)
  let (s, opposing) ← placeCard s opponent .deck SUP_093_B
  let (s, first) ← placeInHand s opponent low
  let (s, _) ← placeInHand s opponent high
  let (announced, announcement) ← (step 64 s (act (.activateAbility source 0 (some target)))).toOption
  let replaced ← runActions announced passBoth
  let (waiting, reveals) ← clash replaced
  let (finished, after) ← if installerWins then
      (step 64 waiting (other (.pickDiscardCard first))).toOption
    else some (waiting, [])
  let (normal, next) ← clash finished
  let winner := if installerWins then payer else opponent
  return announcement.contains (.madePublic payer source SUP_087_B.id) &&
    replaced.activeEffects.any (·.op == .replaceNextClashReveals) &&
    !(waiting.activeEffects.any (·.op == .replaceNextClashReveals)) &&
    reveals.contains (.revealed payer opposing SUP_093_B.id) &&
    reveals.contains (.revealed opponent own (if installerWins then low.id else high.id)) &&
    (reveals ++ after).contains (.clashed payer opponent (some winner)) &&
    !(reveals ++ after).any (fun | .clashWonWith .. | .crowdResponded .. => true | _ => false) &&
    controlledPermanentCount waiting winner prize.id == (if installerWins then 0 else 1) &&
    controlledPermanentCount finished winner prize.id == 1 &&
    (after.any (fun
      | .moved old new (.player fromOwner .hand) (.player intoOwner .graveyard) =>
        old == first && fromOwner == opponent && intoOwner == opponent && after.contains (.discarded opponent new)
      | _ => false) == installerWins) &&
    next.contains (.revealed opponent opposing SUP_093_B.id) &&
    normal.clashesWonThisTurn.length == 2

private def overturn (rival : CardDef) : Option Bool := do
  let (s, _) ← board
  let (s, card) ← placeCard s payer .deck SUP_093_B
  let (s, opposing) ← placeCard s opponent .deck rival
  let (done, events) ← clash s
  return events.contains (.revealed payer card SUP_093_B.id) &&
    events.contains (.revealed opponent opposing rival.id) &&
    events.contains (.crowdResponded payer .boo) == (rival.id != low.id) &&
    events.contains (.clashWonWith payer opponent card) &&
    controlledPermanentCount done payer prize.id == 1

private def victorAfterOverturn (accept : Bool) : Option Bool := do
  let (s, _) ← board HVY.HVY_047
  let (s, newTop) ← placeCard s payer .deck low
  let (s, card) ← placeCard s payer .deck SUP_093_B
  let (s, opposingTop) ← placeCard s opponent .deck high
  let (s, paidWith) ← placeCard s opponent .permanent HVY.HVY_051
  let (waiting, reveals) ← clash s
  let (paid, payment) ← (step 64 waiting (other (.pickMode (if accept then 1 else 0)))).toOption
  let (finished, outcomes) ← if accept then
      (step 64 paid (other (.pickMode 0))).toOption else some (paid, [])
  let winner := if accept then opponent else payer
  return reveals.contains (.crowdResponded payer .boo) &&
    !reveals.any (fun | .clashed .. => true | _ => false) &&
    (payment ++ outcomes).contains (.clashed payer opponent (some winner)) &&
    finished.crowdResponsesThisTurn.contains (payer, .boo) &&
    (finished.zone (.player payer .deck) == (if accept then [newTop, card] else [card, newTop])) &&
    finished.zone (.player opponent .deck) == [opposingTop] &&
    ((finished.locate paidWith).isSome == !accept) &&
    controlledPermanentCount finished winner prize.id == 1

#guard switcheroo true == some true
#guard switcheroo false == some true
#guard [low, even, high].all fun rival => overturn rival == some true
#guard victorAfterOverturn true == some true
#guard victorAfterOverturn false == some true

end FabTest.SuperSlamClashes
