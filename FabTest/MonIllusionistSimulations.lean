module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Monarch Illusionist rule simulations -/

namespace FabTest.MonIllusionistSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) : GameState :=
  let base : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 2
      turnOrder := [payer, opponent], active := some payer, phase := .actionPhase
      pending := [.priority payer 0] }
  ((base.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 3 }

private def shield : CardDef :=
  { id := ⟨"simulation-mandatory-shield"⟩
    front := { name := "Test ward aura", types := [.token], subtypes := [.aura]
               abilities := [.static_ none .self_ (.destroySelfToPreventDamage 1)] } }

-- MON092–MON094 create the selected variant's number of tokens on resolution.
-- MON104 consumes one token per point of damage prevented and ignores loss of life.
private def shieldScenario (count : Nat) (kind : DamageKind) : Option Bool := do
  let instant : CardDef :=
    { id := ⟨"simulation-create-shields"⟩
      front := { name := "Test ward creator", types := [.instant], cost := some { resources := 3 }
                 playEffect := some { body := .prim (.createToken .controller shield.id count) } } }
  let (ready, source) ← placeInHand (table [instant, shield]) payer instant
  let onStack ← runActions ready [⟨.player payer, .playCard source⟩]
  let resolved ← runActions onStack passBoth
  let lostLife := (execPrim resolved payer source [] (.loseLife .controller (.const 2))).1
  let zero := (applyDamageWithPrevention resolved payer kind 0).1
  let first := (applyDamageWithPrevention lostLife payer kind 1).1
  let second := (applyDamageWithPrevention first payer kind count).1
  let shields (state : GameState) := controlledPermanentCount state payer shield.id
  return shields onStack == 0 && shields resolved == count && shields zero == count &&
    shields lostLife == count && lostLife.lifeOf payer == 18 &&
    first.lifeOf payer == 18 && shields first == count - 1 &&
    second.lifeOf payer == 17 && shields second == 0 && second.lifeOf opponent == 20

#guard shieldScenario 3 .physical == some true
#guard shieldScenario 2 .arcane == some true
#guard shieldScenario 1 .physical == some true

private def herald (power : Int) (cost : Nat) (soul goAgain : Bool) : CardDef :=
  { id := ⟨"simulation-phantasm-attacker"⟩
    front := { name := "Test fragile attack", types := [.action], subtypes := [.attack]
               supertypes := [.class_ .illusionist], power := some power, defense := some 3
               cost := some { actionPoints := 1, resources := cost }
               keywords := [.phantasm] ++ (if goAgain then [.goAgain] else [])
               abilities := if soul then [.triggered .onHit false none none
                 { body := .prim (.moveCard .self_ .soul .top false) }] else [] } }

private def blocker (power defense : Int) (illusionist : Bool) : CardDef :=
  { id := ⟨"simulation-phantasm-blocker"⟩
    front := { name := "Test defending attack", types := [.action], subtypes := [.attack]
               supertypes := [.class_ (if illusionist then .illusionist else .brute)]
               power := some power, defense := some defense } }

private def playAttack (state : GameState) (id : ObjId) : Option GameState :=
  runActions state (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))

private def finishDamage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def resolveHit (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

-- MON026–MON028 move a successful attack into soul while retaining its chain link.
private def heraldSoulScenario (power : Int) (goAgain : Bool) : Option Bool := do
  let attack := herald power 1 true goAgain
  let wall := blocker 0 power false
  let (withAttack, id) ← placeInHand (table [attack, wall]) payer attack
  let (ready, wallId) ← placeInHand withAttack opponent wall
  let defending ← playAttack ready id
  let hit ← finishDamage defending
  let resolved ← resolveHit hit
  let finished ← runActions resolved passBoth
  let blocking ← runActions defending [⟨.player opponent, .defendCard wallId⟩]
  let stopped ← finishDamage blocking
  let [cardInSoul] ← some (finished.zone (.player payer .soul)) | none
  let link ← finished.combat.bind CombatChain.activeLink?
  return hit.lifeOf opponent == 20 - power && resolved.pendingTriggers.isEmpty &&
    (finished.cardDefOf? cardInSoul).any (·.id == attack.id) && link.hit &&
    (finished.poolOf payer).actionPoints == (if goAgain then 1 else 0) &&
    stopped.lifeOf opponent == 20 && stopped.pendingTriggers.isEmpty &&
    (stopped.zone (.player payer .soul)).isEmpty

#guard heraldSoulScenario 7 false == some true
#guard heraldSoulScenario 6 true == some true
#guard heraldSoulScenario 5 false == some true

-- MON098–MON103 compare the 6-power Phantasm threshold across the six variants.
-- A destroyed attack skips Go Again as well as damage.
private def fragileScenario (power : Int) (cost : Nat) (goAgain : Bool)
    (defenderPower : Int) (illusionist : Bool) : Option Bool := do
  let attack := herald power cost false goAgain
  let defense := blocker defenderPower 1 illusionist
  let (withAttack, id) ← placeInHand (table [attack, defense]) payer attack
  let (ready, blockId) ← placeInHand withAttack opponent defense
  let defending ← playAttack ready id
  let blocking ← runActions defending [⟨.player opponent, .defendCard blockId⟩]
  let stopped := defenderPower >= 6 && !illusionist
  let after ← if stopped then runActions blocking (⟨.player opponent, .defendDone⟩ :: passBoth) else do
    let damaged ← finishDamage blocking
    runActions damaged passBoth
  return if stopped then
    after.combat.isNone && after.lifeOf opponent == 20 && (after.poolOf payer).actionPoints == 0 &&
      (after.zone (.player payer .graveyard)).length == 1
    else after.lifeOf opponent == 21 - power &&
      (after.poolOf payer).actionPoints == (if goAgain then 1 else 0)

#guard fragileScenario 8 2 false 6 false == some true
#guard fragileScenario 7 2 false 5 false == some true
#guard fragileScenario 6 2 false 6 true == some true
#guard fragileScenario 5 1 true 6 false == some true
#guard fragileScenario 4 1 true 5 false == some true
#guard fragileScenario 3 1 true 6 true == some true

end FabTest.MonIllusionistSimulations
