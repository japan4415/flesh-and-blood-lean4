module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.BeckonSteel

open Fab FabCards FabTest.CruSimulationFixtures

private def beckon := OMN.OMN_238_B
private def sword : CardDef := {
  id := ⟨"Beckon Sword"⟩, front := {
    name := "Fixture Sword", types := [.weapon], subtypes := [.sword, .oneHanded],
    power := some 3, abilities := [WTR.weaponAttackAbility 0] } }
private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[beckon, sword]⟩
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩

private def sharpensThenAttacks (counters : Nat) : Option Bool := do
  let (s, card) ← placeInHand board payer beckon
  let (s, blade) ← placeCard s payer .weapon sword
  let ready := updateSingleObject s blade (·.addCounterVal .plusOnePower counters)
  let attacking ← runActions ready (act (.attackWeapon blade) :: passBoth ++ passBoth)
  let reacting ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth)
  let first ← reacting.combat.bind CombatChain.activeLink?
  let target ← first.attack
  let played ← runActions reacting ([act (.playCard card), act (.pickObjectTarget target)] ++ passBoth)
  let hit ← runActions played passBoth
  let triggered ← resolveSingleTrigger hit
  let finished ← runActions triggered passBoth
  let active ← finished.combat.bind CombatChain.activeLink?
  let generated := decide (3 ≤ counters + 1)
  return beckon.wfBool && (triggered.obj? blade).any (·.plusPowerCounters == counters + 1) &&
    (triggered.zone .stack).length == (if generated then 1 else 0) &&
    active.attackSource == some blade && (active.linkId != first.linkId) == generated &&
    (finished.poolOf payer).actionPoints == 0 && finished.activatedThisTurn == [(blade, 0)] &&
    (!generated || linkAttackPower finished active == 3 + counters + 1)

#guard sharpensThenAttacks 1 == some true
#guard sharpensThenAttacks 2 == some true

end FabTest.BeckonSteel
