module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Crucible of War Guardian rule simulations -/

namespace FabTest.CruGuardianSimulations

open Fab FabTest.CruSimulationFixtures

-- CRU024 motivates distinguishing a repeatable weapon activation from a once-per-turn one
-- (CR 5.2.2, 8.3.1).
private def repeatWeaponAttack (oncePerTurn : Bool) : Option Bool := do
  let hammer : CardDef :=
    { id := ⟨"simulation-repeat-weapon"⟩
      front := { name := "Test hammer", types := [.weapon], subtypes := [.hammer, .twoHanded]
                 power := some 6
                 abilities := [.activated .action oncePerTurn { actionPoints := 1, resources := 4 }
                   [] none false { body := .prim .weaponAttack }] } }
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[hammer]⟩, turn := 3, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let funded := ((initial.setLife payer 20).setLife opponent 20).setPool payer
    { actionPoints := 2, resources := 8 }
  let (ready, weaponId) ← placeCard funded payer .weapon hammer
  let swing : Action := ⟨.player payer, .attackWeapon weaponId⟩
  let firstHalf := swing :: (passBoth ++ passBoth)
  let finish := ⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth)
  let first ← runActions ready (firstHalf ++ finish)
  let firstLink ← first.combat.bind CombatChain.activeLink?
  let enoughAfterFirst := first.poolOf payer == { actionPoints := 1, resources := 4 }
  let sourcePreserved := firstLink.attackSource == some weaponId
  let firstDamage := first.lifeOf opponent == 14 && firstLink.damageDealt == 6
  if oncePerTurn then
    return firstDamage && sourcePreserved && enoughAfterFirst &&
      !((legalActions first).contains swing) && (runActions first [swing]).isNone
  let second ← runActions first (firstHalf ++ finish)
  let secondLink ← second.combat.bind CombatChain.activeLink?
  return firstDamage && sourcePreserved && enoughAfterFirst &&
    (legalActions first).contains swing && secondLink.attackSource == some weaponId &&
    secondLink.turnAttackOrdinal == 2 && secondLink.damageDealt == 6 &&
    second.lifeOf opponent == 8 && second.turn == ready.turn &&
    second.poolOf payer == { actionPoints := 0, resources := 0 } &&
    !((legalActions second).contains swing)

#guard repeatWeaponAttack false == some true
#guard repeatWeaponAttack true == some true

end FabTest.CruGuardianSimulations
