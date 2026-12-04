module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.VambraceOfDetermination

open Fab FabCards.OUT FabTest.CruSimulationFixtures

private def strike : CardDef :=
  { id := ⟨"Vambrace fixture attack"⟩
    front :=
      { name := "Strike", types := [.action], subtypes := [.attack]
        cost := some { actionPoints := 1 }, power := some 6, defense := some 3 } }

private def ready : GameState :=
  let state : GameState :=
    { config := .ccDuel, cards := ⟨[OUT_174, strike]⟩, active := some payer
      turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((state.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 2 }

private def attack (state : GameState) : Option GameState := do
  let (state, id) ← placeInHand state payer strike
  runActions state (⟨.player payer, .playCard id⟩ :: passBoth ++ passBoth)

private def offered (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: passBoth)

private def activation : Option Bool := do
  let (state, arms) ← placeCard ready payer .arms OUT_174
  let declared ← attack state
  let reaction ← offered declared
  let activate : Action := ⟨.player payer, .activateAbility arms 0 none none⟩
  let armed ← runActions reaction (activate :: passBoth)
  let eligible := (legalActions reaction).contains activate && !(legalActions armed).contains activate
  let shield : ReplacementEffect :=
    { id := armed.nextTimestamp + 1, source := arms, controller := opponent, stage := .prevention
      action := .shieldPrevent 3 }
  let shielded := { armed with activeReplacements := armed.activeReplacements ++ [shield] }
  let redirected := (applyDamageWithPrevention shielded opponent .arcane 1).1
  let struck ← runActions shielded passBoth
  let physical := (applyDamageWithPrevention struck opponent .physical 1).1
  return eligible && (armed.poolOf payer).resources == 1 &&
    redirected.lifeOf opponent == 20 && redirected.activeReplacements.any
      (·.action == .reduceNextPhysicalPrevention 1) &&
    struck.lifeOf opponent == 16 && physical.lifeOf opponent == 15 &&
    !struck.activeReplacements.any (·.action == .reduceNextPhysicalPrevention 1)

private def ordering : Bool :=
  let reducer : ReplacementEffect :=
    { id := 1, source := ⟨0⟩, controller := payer, stage := .prevention
      action := .reduceNextPhysicalPrevention 1 }
  let large : ReplacementEffect :=
    { id := 2, source := ⟨1⟩, controller := opponent, stage := .prevention, action := .shieldPrevent 5 }
  let small : ReplacementEffect :=
    { id := 3, source := ⟨2⟩, controller := opponent, stage := .prevention
      action := .shieldPrevent 1, rewardToken := some (opponent, ⟨"Ordering token"⟩) }
  let effects := [reducer, large, small]
  let state := { ready with nextTimestamp := 4, activeReplacements := effects }
  let proposed := ({ event := .damage opponent .physical 3 } : ReplacementState).armPreventionReductions effects
  let largeFirst := applyReplacementPipeline [large.id] effects proposed
  let smallFirst := applyReplacementPipeline [small.id] effects proposed
  (damagePreventionFrame? state opponent .physical 3).isSome &&
    largeFirst.shieldRemainders.lookup large.id == some 2 &&
    smallFirst.shieldRemainders.lookup large.id == some 2 &&
    !largeFirst.preventionRewards.isEmpty && smallFirst.preventionRewards.isEmpty &&
    largeFirst.usedPreventionReductions == [reducer.id] && smallFirst.usedPreventionReductions == [reducer.id]

private def defending (pay : Bool) : Option Bool := do
  let state := ready.setPool opponent { resources := 1 }
  let (state, arms) ← placeCard state opponent .arms OUT_174
  let declared ← attack state
  let defending ← runActions declared [⟨.player opponent, .defendCard arms⟩, ⟨.player opponent, .defendDone⟩]
  let deciding ← resolveSingleTrigger defending
  let settled ← runActions deciding [⟨.player opponent, .pickMay pay⟩]
  let link ← settled.combat.bind CombatChain.activeLink?
  let closed ← runActions settled (passBoth ++ passBoth ++ passBoth ++ passBoth)
  return linkTotalDefense settled link == (if pay then 1 else 0) &&
    (closed.zone (.player opponent .arms)).isEmpty == pay &&
    (closed.zone (.player opponent .graveyard)).length == (if pay then 1 else 0)

#guard OUT_174.wfBool
#guard activation == some true
#guard ordering
#guard defending true == some true
#guard defending false == some true

end FabTest.VambraceOfDetermination
