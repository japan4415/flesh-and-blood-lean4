module

import FabCards.DTD
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.MirageStateSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def reaction := DTD.DTD_218_R
private def spectralShield := MON.MON_104

private def testAttack (power : Int) (illusionist : Bool := false) : CardDef :=
  { id := ⟨"Mirage fixture attack " ++ toString power ++ (if illusionist then " Illusionist" else "")⟩
    front := {
      name := "Mirage fixture attack", types := [.action], subtypes := [.attack],
      power := some power, defense := some 3, cost := some { actionPoints := 1 },
      supertypes := if illusionist then [.class_ .illusionist] else [.generic] } }

private def powerSurge : CardDef :=
  { id := ⟨"Mirage fixture instant"⟩
    front := {
      name := "Mirage fixture instant", types := [.instant], cost := some {},
      playEffect := some { body := .grant (.obj .currentAttack) (.addPower (.const 1)) .thisChainLink } } }

private def board (cards : List CardDef) : GameState :=
  let start : GameState := {
    config := .ccDuel, cards := ⟨reaction :: powerSurge :: spectralShield :: cards⟩,
    turn := 6, active := some payer, turnOrder := [payer, opponent], phase := .actionPhase,
    pending := [.priority payer 0] }
  ((start.setLife payer 24).setLife opponent 24).setPool payer { resources := 10, actionPoints := 2 }

private def resolveMirage (s : GameState) : Option GameState := do
  let [trig] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart opponent⟩,
    ⟨.player opponent, .pickTrigger trig.id⟩] ++ passBoth)

private def flickerTest (power : Int) (illusionist boost : Bool) : Option Bool := do
  let attack := testAttack power illusionist
  let (s, atk) ← placeInHand (board [attack]) payer attack
  let (s, flicker) ← placeInHand s opponent reaction
  let (s, instant) ← placeInHand s payer powerSurge
  let defending ← runActions s (⟨.player payer, .playCard atk⟩ :: (passBoth ++ passBoth))
  let cast ← runActions defending ([⟨.player opponent, .defendDone⟩] ++ passBoth ++
    [⟨.player payer, .pass⟩, ⟨.player opponent, .playCard flicker⟩])
  let blocked ← runActions cast passBoth.reverse
  let link ← blocked.combat.bind CombatChain.activeLink?
  let defender ← link.defending.head?
  let waiting ← if boost then runActions blocked (⟨.player payer, .playCard instant⟩ :: passBoth)
    else some blocked
  let triggers := !illusionist && decide (power + (if boost then 1 else 0) ≥ 6)
  let after ← if triggers then resolveMirage waiting else some waiting
  let noDupes := (queueCombatStateTriggers waiting).pendingTriggers == waiting.pendingTriggers
  return linkTotalDefense blocked link == 5 && noDupes &&
    (waiting.pendingTriggers.length == if triggers then 1 else 0) &&
    ((after.locate defender).isNone == triggers) &&
    (after.zone (.player opponent .graveyard)).length == (if triggers then 1 else 0)

#guard flickerTest 6 false false == some true
#guard flickerTest 6 true false == some true
#guard flickerTest 5 false false == some true
#guard flickerTest 5 false true == some true

private def countsDefenders (card : CardDef) : Option Bool := do
  let (s, source) ← placeInHand (board [card, testAttack 6, testAttack 5]) payer card
  let (s, high) ← placeInHand s opponent (testAttack 6)
  let (s, low) ← placeInHand s opponent (testAttack 5)
  let blocked ← runActions s (⟨.player payer, .playCard source⟩ :: (passBoth ++ passBoth))
  let checked ← runActions blocked [⟨.player opponent, .defendCard high⟩, ⟨.player opponent, .defendCard low⟩]
  let link ← checked.combat.bind CombatChain.activeLink?
  return linkAttackPower checked link == clampNonNeg (card.front.power.getD 0) + 1

#guard [PEN.PEN_130_R, PEN.PEN_131_Y, PEN.PEN_132_B].all fun card => countsDefenders card == some true

private def spectralDefense (card : CardDef) : Option Bool := do
  let atk := testAttack 6
  let (s, source) ← placeInHand (board [card, atk]) payer atk
  let (s, block) ← placeInHand s opponent card
  let defending ← runActions s (⟨.player payer, .playCard source⟩ :: (passBoth ++ passBoth))
  let guarded ← runActions defending [⟨.player opponent, .defendCard block⟩, ⟨.player opponent, .defendDone⟩]
  let destroyed ← resolveMirage guarded
  let [leave] := destroyed.pendingTriggers | none
  let rewarded ← runActions destroyed ([⟨.player payer, .pickTriggerStart opponent⟩,
    ⟨.player opponent, .pickTrigger leave.id⟩] ++ passBoth)
  return controlledPermanentCount rewarded opponent spectralShield.id == 1

#guard [PEN.PEN_133_R, PEN.PEN_134_Y, PEN.PEN_135_B].all fun card => spectralDefense card == some true

end FabTest.MirageStateSimulations
