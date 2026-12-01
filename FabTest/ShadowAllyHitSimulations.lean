module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.ShadowAllyHitSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def filler : CardDef := {
  id := ⟨"shadow-ally-hit-fixture-filler"⟩
  front := { name := "Fixture attack", types := [.action], subtypes := [.attack] }
}

private def rune : CardDef := {
  id := ⟨"shadow-ally-hit-fixture-rune"⟩
  front := { name := "Fixture Runechant Aura", types := [.action], subtypes := [.aura] }
}

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, filler, rune, IAR.IAR_222]⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 8, actionPoints := 3 }

private def ally (card : CardDef) : Option (GameState × ObjId) := do
  let activation := Ability.activated .action false { actionPoints := 1 } [] none false
    { body := .prim .allyAttack }
  let enabled := { card with front := { card.front with abilities := activation :: card.front.abilities } }
  placeCard (board enabled) payer .permanent enabled

private def attack (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (⟨.player payer, .activateAbility id 0⟩ :: passBoth ++ passBoth)

private def getHit (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)

private def resolveTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def restless (card : CardDef) (zone : ZoneKind) : Option Bool := do
  let (s, fighter) ← ally card
  let (s, choice) ← placeCard s opponent zone filler
  let attacked ← attack s fighter
  let hit ← getHit attacked
  let selecting ← resolveTrigger hit
  let .chooseShuffleCards owner 1 [only] [] false _ :: _ := selecting.pending | none
  let banished ← runActions selecting [⟨.player opponent, .pickShuffleCard (some choice)⟩,
    ⟨.player opponent, .pickShuffleCard none⟩]
  return owner == opponent && only == choice && banished.lifeOf opponent == 37 &&
    (banished.zone (.player opponent zone)).isEmpty &&
    (banished.zone (.player opponent .banished)).length == 1

#guard restless IAR.IAR_064_R .hand == some true
#guard restless IAR.IAR_065_R .arsenal == some true

private def corpse : Option Bool := do
  let (s, fighter) ← ally IAR.IAR_090
  let attacking ← attack s fighter
  let link ← attacking.combat.bind CombatChain.activeLink?
  let effect : ContinuousEffect := {
    id := attacking.nextTimestamp, source := fighter, controller := payer, target := .obj fighter,
    op := .loseAllAbilities, timestamp := ⟨attacking.nextTimestamp⟩ }
  let muted := { attacking with activeEffects := effect :: attacking.activeEffects }
  return linkHasKeyword attacking link .goAgain && !linkHasKeyword muted link .goAgain

#guard corpse == some true

private def steed : Option Bool := do
  let (s, fighter) ← ally IAR.IAR_089_R
  let attacking ← attack s fighter
  let before ← attacking.combat.bind CombatChain.activeLink?
  let hit ← getHit attacking
  let resolved ← resolveTrigger hit
  let after ← resolved.combat.bind CombatChain.activeLink?
  return !linkHasKeyword attacking before .goAgain && linkHasKeyword resolved after .goAgain

#guard steed == some true

private def gate (origin : ZoneKind) (faceDown : Bool) : Option Bool := do
  let card := IAR.IAR_166_R
  let (s, id) ← placeCard (board card) payer origin card
  let (next, _, events) ← banishOne s id faceDown
  let queued := queueRuleEventTriggers next events (before := some s)
  let expected := !faceDown && (origin == .hand || origin == .deck)
  let finished ← if expected then do
    let (ordered, _) ← (advance 64 { queued with pending := [.flushTriggers, .priority payer 0] } []).toOption
    resolveTrigger ordered
  else some queued
  return queued.pendingTriggers.length == (if expected then 1 else 0) &&
    controlledPermanentCount finished payer IAR.IAR_222.id == (if expected then 1 else 0)

#guard gate .hand false == some true
#guard gate .deck false == some true
#guard gate .graveyard false == some true
#guard gate .hand true == some true

private def sinspeaker : Option Bool := do
  let card := IAR.IAR_112_R
  let (s, id) ← placeCard (board card) payer .banished card
  let (s, target) ← placeCard s payer .deck rune
  let (s, _) ← placeCard s payer .deck filler
  let live ← runActions s [⟨.player payer, .playCard id⟩]
  let ready ← match live.pending with
    | .chooseOptionalPlayCost .. :: _ => runActions live [⟨.player payer, .pickMay false⟩]
    | _ => some live
  let declared ← runActions ready passBoth
  let choosing ← resolveTrigger declared
  let search ← runActions choosing [⟨.player payer, .pickMay true⟩]
  let .chooseShuffleCards viewer 1 [only] [] false _ :: _ := search.pending | none
  let found ← runActions search [⟨.player payer, .pickShuffleCard (some target)⟩,
    ⟨.player payer, .pickShuffleCard none⟩]
  return viewer == payer && only == target && controlledPermanentCount found payer rune.id == 1

#guard sinspeaker == some true

end FabTest.ShadowAllyHitSimulations
