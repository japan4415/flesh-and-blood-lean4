module

import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.MpwAndAgain

open Fab FabCards FabTest.CruSimulationFixtures

private def again := MPW.MPW_028_B
private def sword := MPW.MPW_007
private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[again, sword]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 4 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def scenario (sharpened attacked : Bool) : Option (GameState × ObjId × ObjId) := do
  let (s, action) ← placeInHand board payer again
  let (s, blade) ← placeCard s payer .weapon sword
  return ({ s with
    weaponSourcesAttackedThisTurn := if attacked then [blade] else []
    weaponAttacksThisTurn := if attacked then [(payer, [.sword])] else []
    sharpenedThisTurn := if sharpened then [{ player := payer, target := blade, wasSword := true }] else []
    activatedThisTurn := [(blade, 0)] }, action, blade)

private def legalWhen (sharpened attacked : Bool) : Option Bool := do
  let (s, action, _) ← scenario sharpened attacked
  return (legalActions s).contains (act (.playCard action))

private def generated : Option Bool := do
  let (s, action, blade) ← scenario true true
  let attacked ← runActions s ([act (.playCard action), act (.pickWeaponTarget blade)] ++ passBoth)
  let link ← attacked.combat.bind CombatChain.activeLink?
  return again.wfBool &&
    (attacked.zone .stack).isEmpty &&
    attacked.attacksWithWeaponThisTurn payer blade == 2 &&
    attacked.activatedThisTurn == [(blade, 0)] && link.attackSource == some blade &&
    (attacked.poolOf payer).actionPoints == 1 && (attacked.poolOf payer).resources == 3 &&
    linkAttackPower attacked link == 3

private def waitsForNextLink : Option Bool := do
  let (s, action, blade) ← scenario true true
  let (s, first) ← placeCard s payer .weapon sword
  let attacking ← runActions s (act (.attackWeapon first) :: passBoth ++ passBoth)
  let reacting ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth)
  let current ← reacting.combat.bind CombatChain.activeLink?
  let permission : ContinuousEffect := {
    id := reacting.nextTimestamp, source := action, controller := payer, target := .player payer
    op := .playMatchingCardsAsInstant .any, timestamp := ⟨reacting.nextTimestamp⟩ }
  let before := { reacting with activeEffects := permission :: reacting.activeEffects }
  let queued ← runActions before ([act (.playCard action true), act (.pickWeaponTarget blade)] ++ passBoth)
  let [_] := queued.zone .stack | none
  let waiting ← queued.combat.bind CombatChain.activeLink?
  let finished ← runActions queued (passBoth ++ passBoth ++ passBoth)
  let second ← finished.combat.bind CombatChain.activeLink?
  return resolvableStack queued == [] && waiting.linkId == current.linkId &&
    second.attackSource == some blade && second.linkId != current.linkId &&
    (finished.zone .stack).isEmpty && second.attack.any (finished.zone .combatChain).contains &&
    (finished.poolOf payer).actionPoints == 1

#guard legalWhen true false == some false
#guard legalWhen false true == some false
#guard legalWhen true true == some true
#guard generated == some true
#guard waitsForNextLink == some true

end FabTest.MpwAndAgain
