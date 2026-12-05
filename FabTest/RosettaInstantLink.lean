module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.RosettaInstantLink

open Fab FabCards FabTest.CruSimulationFixtures

private def instant : CardDef := {
  id := ⟨"Rosetta instant fixture"⟩
  front := { name := "Instant fixture", types := [.instant], cost := some {} } }

private def actionAtInstantSpeed : CardDef := {
  id := ⟨"Rosetta action at instant speed fixture"⟩
  front := { name := "Action fixture", types := [.action], cost := some { actionPoints := 1 } } }

private def aura (cost : Nat) : CardDef := {
  id := ⟨s!"Rosetta aura fixture {cost}"⟩
  front := { name := "Aura fixture", types := [.action], subtypes := [.aura], cost := some { resources := cost } } }

private def auraToken : CardDef := {
  id := ⟨"Rosetta aura token fixture"⟩
  front := { name := "Aura token fixture", types := [.token], subtypes := [.aura] } }

private def board (attack : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[attack, instant, actionAtInstantSpeed, aura 1, aura 2, auraToken]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 4, actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def firstTrigger (s : GameState) (attack : ObjId) : Option GameState :=
  runActions s (act (.playCard attack) :: passBoth)

private def watcher (s : GameState) : Bool :=
  s.delayedTriggers.any fun trigger => match trigger.watch with
    | .nextInstantCardThisLink .. => true
    | _ => false

private def blast (card : CardDef) (chooseToken : Bool) : Option Bool := do
  let (s, attack) ← placeInHand (board card) payer card
  let (s, spell) ← placeInHand s payer instant
  let (s, cheap) ← placeCard s opponent .permanent (aura 1)
  let (s, expensive) ← placeCard s opponent .permanent (aura 2)
  let (s, token) ← addObject s (.player opponent .permanent) {
    kind := .token auraToken.id, owner := opponent, controller := opponent, timestamp := ⟨0⟩ } .top
  let opening ← firstTrigger s attack
  let armed ← resolveSingleTrigger opening
  let declared ← runActions armed [act (.playCard spell), act (.pickTriggerStart payer)]
  let [trigger] := declared.pendingTriggers | none
  let pick (target : ObjId) := act (.pickTrigger trigger.id none (some target))
  let offered ← runActions declared (pick (if chooseToken then token else cheap) :: passBoth)
  let done ← runActions offered [act (.pickMay true)]
  let hand := done.zone (.player opponent .hand)
  return card.wfBool && watcher armed && !watcher done &&
    (legalActions declared).contains (pick cheap) && (legalActions declared).contains (pick token) &&
    !(legalActions declared).contains (pick expensive) &&
    (done.zone (.player opponent .permanent)).contains expensive &&
    (if chooseToken then
      hand.isEmpty && done.locate token == none && done.locate cheap == some (.player opponent .permanent)
    else
      hand.any (fun id => (done.cardDefOf? id).any (·.id == (aura 1).id)) && done.locate cheap == none)

#guard [ROS.ROS_079_R, ROS.ROS_080_Y, ROS.ROS_081_B].all fun card => blast card false == some true
#guard blast ROS.ROS_079_R true == some true

private def gone (afterDamage : Bool) : Option Bool := do
  let card := ROS.ROS_076_R
  let (s, attack) ← placeInHand (board card) payer card
  let (s, spell) ← placeInHand s payer instant
  let opening ← firstTrigger s attack
  let armed ← resolveSingleTrigger opening
  let reaction ← runActions armed (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth)
  let ready ← if afterDamage then runActions reaction passBoth else some reaction
  let link ← ready.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let effect : ContinuousEffect := {
    id := 80, source, controller := payer, target := .obj source, op := .grantKeyword .goAgain
    duration := .thisChainLink, timestamp := ⟨80⟩ }
  let ready := { ready with activeEffects := [effect] }
  let triggered ← runActions ready [act (.playCard spell)]
  let offered ← resolveSingleTrigger triggered
  let returned ← runActions offered [act (.pickMay true)]
  let inHand := (returned.zone (.player payer .hand)).any fun id => (returned.cardDefOf? id).any (·.id == card.id)
  let finished ← runActions returned (passBoth ++ passBoth)
  return card.wfBool && !watcher returned && inHand &&
    (if afterDamage then
      returned.combat.isSome && finished.lifeOf opponent == 36 && (finished.poolOf payer).actionPoints == 1
    else finished.combat.isNone && finished.lifeOf opponent == 40 && (finished.poolOf payer).actionPoints == 0)

#guard gone false == some true
#guard gone true == some true

private def excludedTiming : Option Bool := do
  let card := ROS.ROS_076_R
  let (s, attack) ← placeInHand (board card) payer card
  let (s, spell) ← placeInHand s payer instant
  let (s, other) ← placeInHand s payer actionAtInstantSpeed
  let (s, later) ← placeInHand s payer instant
  let opening ← firstTrigger s attack
  let [trigger] := opening.pendingTriggers | none
  let stacked ← runActions opening [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let early ← runActions stacked [act (.playCard spell)]
  let armed ← runActions early (passBoth ++ passBoth)
  let permission : ContinuousEffect := {
    id := 80, source := other, controller := payer, target := .player payer
    op := .nextCardAsInstant .any 0, timestamp := ⟨80⟩ }
  let asInstant ← runActions { armed with activeEffects := [permission] } [act (.playCard other true)]
  let nextCombat := armed.combat.map fun chain =>
    chain.updateActiveLink fun link => { link with linkId := ⟨link.linkId.n + 1⟩ }
  let afterLink ← runActions { armed with combat := nextCombat } [act (.playCard later)]
  return early.pendingTriggers.isEmpty && !watcher early && watcher armed &&
    asInstant.pendingTriggers.isEmpty && watcher asInstant && afterLink.pendingTriggers.isEmpty

#guard excludedTiming == some true

end FabTest.RosettaInstantLink
