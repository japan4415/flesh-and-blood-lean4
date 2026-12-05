module

import FabTest.EleFusionFixtures
import FabCards.ThroughEle
meta import FabTest.EleFusionFixtures
meta import FabCards.ThroughEle

/-! # Tales of Aria Runeblade weapons and on-attack arcane damage -/

namespace FabTest.EleClassRunebladeWeaponSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 3 }

private def strike (name : String) (power : Int) (cost : Nat) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some 3,
               supertypes := [.class_ .runeblade], cost := some { resources := cost, actionPoints := 1 } } }

private def attackPhase (state : GameState) (action : Action) : Option GameState :=
  runActions state (action :: (passBoth ++ passBoth))

private def deal (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def trigger (state : GameState) (target : Option PlayerId := none) : Option GameState := do
  let [only] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger only.id target⟩] ++ passBoth)

-- ELE222–ELE223 require both paid card types. A weapon does not provide
-- the missing attack action, and Duskblade clears its counters at end.
private def weaponLine (dusk priorAttack priorAction selfTarget : Bool) (lateAction : Bool := false) : Option Bool := do
  let target := if selfTarget then payer else opponent
  let sword ← FabCards.throughEleDB.find? ⟨if dusk then "ELE_223" else "ELE_222"⟩
  let attack := strike "Test earlier attack action" 2 0
  let hit := if lateAction then withSingleFusionCost attack .earth else attack
  let utility : CardDef :=
    { id := ⟨"simulation-runeblade-prior-nonattack"⟩
      front := { name := "Test earlier non-attack action", types := [.action], cost := some { actionPoints := 1 },
                 supertypes := [.talent .earth], instantTiming := some .afterFusion } }
  let (armed, blade) ← placeCard (board [sword, hit, utility]) payer .weapon sword
  let primed := if dusk then updateSingleObject armed blade (fun obj => obj.addCounterVal .plusOnePower 1) else armed
  let (withThreat, first) ← placeInHand primed payer hit
  let (ready, second) ← placeInHand withThreat payer utility
  let play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩
  let begins ← if priorAttack then do
    let inPlay ← if lateAction then do
      let (paid, _) ← playSingleFusion ready payer first second true
      runActions paid (passBoth ++ passBoth)
      else attackPhase ready (play first)
    let damaged ← deal inPlay
    runActions damaged (passBoth ++ passBoth)
    else some ready
  let afterAction ← if priorAction then runActions begins (play second :: passBoth) else some begins
  let attacking ← runActions afterAction (⟨.player payer, .attackWeapon blade⟩ :: passBoth)
  let allowed := priorAttack && (priorAction || lateAction)
  let chosenTarget := if dusk then none else some target
  let resolved ← if lateAction then do
    let [only] ← some attacking.pendingTriggers | none
    let stacked ← runActions attacking [
      ⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger only.id chosenTarget⟩]
    runActions stacked (⟨.player payer, .playCard second true⟩ :: (passBoth ++ passBoth))
    else trigger attacking chosenTarget
  let defending ← runActions resolved passBoth
  let link ← defending.combat.bind CombatChain.activeLink?
  let damaged ← deal defending
  let closed ← runActions damaged (passBoth ++ passBoth)
  let pending := beginEndPhase closed payer []
  let phase := { pending with pending := if pending.pendingTriggers.isEmpty then [] else [.flushTriggers, .resolveStack] }
  let start ← ((advance 64 phase []).toOption).map Prod.fst
  let endResolution ← if dusk then do
    let [only] ← some start.pendingTriggers | none
    runActions start [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger only.id⟩]
    else some start
  let power := if dusk then (if allowed then 4 else 3) else 2
  let arcane := if !dusk && allowed then 2 else 0
  return sword.status == .full && attacking.pendingTriggers.length == 1 &&
    (afterAction.attackActionCardsPlayedThisTurn.contains payer) == priorAttack &&
    (closed.attackActionCardsPlayedThisTurn.contains payer) == priorAttack &&
    !(legalActions closed).contains ⟨.player payer, .attackWeapon blade⟩ &&
    linkAttackPower defending link == power && (closed.poolOf payer).resources == 3 &&
    resolved.arcaneDamageDealtTo payer target == arcane &&
    closed.lifeOf payer == (if selfTarget then 30 - Int.ofNat arcane else 30) &&
    closed.lifeOf opponent == 30 - Int.ofNat power - (if priorAttack then 2 else 0) -
      (if selfTarget then 0 else Int.ofNat arcane) &&
    (endResolution.obj? blade).any (fun obj => obj.plusPowerCounters == (if dusk && allowed then 2 else 0))

#guard [true, false].all fun dusk => [true, false].all fun priorAttack =>
  [true, false].all fun priorAction => [true, false].all fun self =>
    weaponLine dusk priorAttack priorAction self == some true

-- An action played as an instant in response can satisfy the trigger's resolution condition.
#guard [true, false].all fun dusk => weaponLine dusk true false false true == some true

-- ELE230–ELE232 deal one arcane point before defense. A prevention
-- effect can remove that event without weakening the physical attack.
private def steelblade (power : Int) (self shield : Bool) : Option Bool := do
  let target := if self then payer else opponent
  let base := strike "Test Runeblade on-attack arcane source" power 1
  let card := { base with front := { base.front with abilities := [
    .triggered .onAttack false none none { body := .prim (.dealDamage .arcane (.seated target) (.const 1)) }] } }
  let (ready, id) ← placeInHand (board [card]) payer card
  let shielded := if shield then
    (execPrim ready target id [] (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane))).1 else ready
  let fighting ← runActions shielded (⟨.player payer, .playCard id⟩ :: passBoth)
  let struck ← trigger fighting
  let defending ← runActions struck passBoth
  let link ← defending.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let dealt ← deal defending
  let arcane := if shield then 0 else 1
  return (struck.poolOf payer).resources == 3 && struck.arcaneDamageFrom live == arcane &&
    struck.lifeOf target == 30 - Int.ofNat arcane &&
    linkAttackPower defending link == power.toNat &&
    dealt.lifeOf opponent == struck.lifeOf opponent - power

#guard [4, 3, 2].all fun power => [true, false].all fun self => [true, false].all fun shield =>
  steelblade power self shield == some true

end FabTest.EleClassRunebladeWeaponSimulations
