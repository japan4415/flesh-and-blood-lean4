module

import FabCards.EVR
import FabCards.MON
import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.MON
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.IllusionistPreparationSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def weaponlessAttack (name : String) (power : Int) : CardDef :=
  { id := ⟨"illusionist-preparation-" ++ name⟩
    front := {
      name, types := [.action], subtypes := [.attack], supertypes := [.class_ .brute],
      power := some power, defense := some 3, cost := some { actionPoints := 1 } } }

private def attack := weaponlessAttack "Fixture attack" 3
private def powerfulDefense := weaponlessAttack "Fixture defense" 6

private def between : CardDef :=
  { id := ⟨"illusionist-preparation-between"⟩
    front := {
      name := "Fixture nonattack", types := [.action], keywords := [.goAgain],
      cost := some { actionPoints := 1 } } }

private def board (spell : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[spell, attack, powerfulDefense, between]⟩
    active := some payer, turn := 7, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 4, resources := 10 }

private def played (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (⟨.player payer, .playCard id⟩ :: passBoth)

private def preparation (spell : CardDef) (basePower power : Nat) (withDraw : Bool) : Option Bool := do
  let (s, spellId) ← placeInHand (board spell) payer spell
  let (s, utility) ← placeInHand s payer between
  let (s, first) ← placeInHand s payer attack
  let (s, next) ← placeInHand s payer attack
  let (s, defense) ← placeInHand s opponent powerfulDefense
  let (s, _) ← placeCard s payer .deck between
  let staged ← played s spellId
  let unspent ← played staged utility
  let onChain ← played unspent first
  let link ← onChain.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let blocking ← runActions onChain passBoth
  let beforeClose ← runActions blocking [⟨.player opponent, .defendCard defense⟩,
    ⟨.player opponent, .defendDone⟩, ⟨.player payer, .pass⟩]
  let (closed, events) ← (step 64 beforeClose ⟨.player opponent, .pass⟩).toOption
  let finished ← if withDraw then do
      let [trigger] := closed.pendingTriggers | none
      runActions closed [⟨.player payer, .pickTriggerStart payer⟩,
        ⟨.player payer, .pickTrigger trigger.id⟩]
    else some closed
  let later ← played finished next
  let ordinary ← later.combat.bind CombatChain.activeLink?
  return events.contains (.destroyed source) && finished.combat.isNone &&
    (onChain.characteristics source).any (fun live => live.basePower == some (Int.ofNat basePower) &&
      live.supertypes.contains (.class_ .illusionist) && live.supertypes.contains (.class_ .brute)) &&
    linkAttackPower onChain link == power && linkHasKeyword onChain link .phantasm &&
    linkAttackPower later ordinary == 3 && !linkHasKeyword later ordinary .phantasm &&
    (finished.zone (.player payer .hand)).length == (if withDraw then 2 else 1)

#guard [(MON.MON_095_R,8), (MON.MON_096_Y,7), (MON.MON_097_B,6)].all
  (fun (card, power) => preparation card 3 power false == some true)

#guard [(EVR.EVR_150_R,7), (EVR.EVR_151_Y,6), (EVR.EVR_152_B,5)].all
  (fun (card, power) => preparation card 3 power true == some true)

#guard [(UPR.UPR_155_R,8), (UPR.UPR_156_Y,7), (UPR.UPR_157_B,6)].all
  (fun (card, power) => preparation card power power false == some true)

end FabTest.IllusionistPreparationSimulations
