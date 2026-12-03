module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.DelayedArrowReturn

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef :=
  { id := ⟨"Fixture Return Fire attack"⟩
    front := {
      name := "Fixture Return Fire attack", types := [.action], subtypes := [.attack],
      cost := some { actionPoints := 1 }, power := some 6 } }

private def arrow : CardDef :=
  { id := ⟨"Fixture Return Fire arrow"⟩
    front := {
      name := "Fixture Return Fire arrow", types := [.action], subtypes := [.attack, .arrow],
      cost := some { actionPoints := 1 }, power := some 4 } }

private def bow : CardDef :=
  { id := ⟨"Fixture Return Fire bow"⟩
    front := { name := "Fixture Return Fire bow", types := [.weapon], subtypes := [.bow, .twoHanded] } }

private def act (player : PlayerId) (kind : ActionKind) : Action := ⟨.player player, kind⟩

private def offered : Option (GameState × ObjId) := do
  let block := SEA.SEA_099_R
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[attack, block, arrow, bow]⟩, active := some payer,
    turn := 5, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((setup.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, attacking) ← placeInHand s payer attack
  let (s, _) ← placeCard s opponent .weapon bow
  let (s, blocking) ← placeInHand s opponent block
  let (s, available) ← placeInHand s opponent arrow
  let (s, _) ← placeInHand s opponent attack
  let defending ← runActions s (act payer (.playCard attacking) :: passBoth ++ passBoth)
  let blocked ← runActions defending [act opponent (.defendCard blocking), act opponent .defendDone]
  let fulfilled ← resolveSingleTrigger blocked
  return (fulfilled, available)

private def scheduled : Option (GameState × ObjId) := do
  let (s, available) ← offered
  let entered ← runActions s [act opponent (.pickShuffleCard (some available)), act opponent (.pickShuffleCard none)]
  let [banished] := entered.zone (.player opponent .banished) | none
  return (entered, banished)

private def start (s : GameState) (player : PlayerId) (turn : Nat) : Option GameState :=
  (advance 64 { s with
    active := some player, turn, phase := .startPhase, combat := none
    pending := [.startPhaseWork player, .actionPhaseStart player] } []).toOption.map Prod.fst

private def resolveStart (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s [act opponent (.pickTriggerStart opponent), act opponent (.pickTrigger trigger.id)]

private def mainScenario : Option Bool := do
  let (s, banished) ← scheduled
  let early ← start s opponent s.turn
  let other ← start early payer (s.turn + 1)
  let ready ← start other opponent (s.turn + 2)
  let finished ← resolveStart ready
  let [loaded] := finished.zone (.player opponent .arsenal) | none
  let attacking ← runActions finished (act opponent (.playCard loaded) :: passBoth.reverse)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return SEA.SEA_099_R.front.wfBool &&
    (s.obj? banished).any (!·.faceDown) &&
    early.delayedTriggers.length == 1 && other.delayedTriggers.length == 1 &&
    ready.delayedTriggers.isEmpty && finished.delayedTriggers.isEmpty &&
    finished.locate banished == none && (finished.obj? loaded).any (!·.faceDown) &&
    linkAttackPower attacking link == 7

#guard mainScenario == some true

private def ineligible (full : Bool) : Option Bool := do
  let (s, original) ← scheduled
  let (setup, id) ← if full then do
      let (state, _) ← placeCard s opponent .arsenal attack
      some (state, original)
    else do
      let (away, hand) ← moveObj s original (.player opponent .hand) .top false
      moveObj away hand (.player opponent .banished) .top false
  let ready ← start setup opponent (s.turn + 2)
  let finished ← resolveStart ready
  return finished.locate id == some (.player opponent .banished) &&
    (finished.zone (.player opponent .arsenal)).length == (if full then 1 else 0)

#guard ineligible true == some true && ineligible false == some true

private def declined : Option Bool := do
  let (s, available) ← offered
  let .chooseShuffleCards chooser 1 candidates _ _ _ :: _ := s.pending | none
  let skipped ← runActions s [act opponent (.pickShuffleCard none)]
  return chooser == opponent && candidates == [available] &&
    skipped.delayedTriggers.isEmpty && skipped.locate available == some (.player opponent .hand)

#guard declined == some true

end FabTest.DelayedArrowReturn
