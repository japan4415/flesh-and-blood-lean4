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

-- CRU025 motivates combining a paid destruction, a turn-wide keyword filter, and Temper
-- (CR 5.2.2, 6.2, 8.3.5, 8.3.10).
private def crushOnlyBonus : Option Bool := do
  let equipment : CardDef :=
    { id := ⟨"simulation-crush-equipment"⟩
      front := { name := "Test arm equipment", types := [.equipment], subtypes := [.arms]
                 defense := some 2, keywords := [.temper]
                 abilities := [.activated .action false { actionPoints := 1, resources := 3 }
                   [{ cost := .destroySelf }] none true
                   { body := .grant (.allAttacks { keywords := [.crush] })
                       (.addPower (.const 2)) .thisTurn }] } }
  let strike (id : String) (keywords : List KeywordInst) : CardDef :=
    { id := ⟨id⟩
      front := { name := "Test attack", types := [.action], subtypes := [.attack], power := some 5
                 cost := some { actionPoints := 1 }, keywords := keywords } }
  let crush := strike "simulation-crush-attack" [.crush, .goAgain]
  let plain := strike "simulation-non-crush-attack" []
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨[equipment, crush, plain]⟩, turn := 3
      active := some payer, phase := .actionPhase, turnOrder := [payer, opponent]
      pending := [.priority payer 0] }
  let funded := ((initial.setLife payer 20).setLife opponent 20).setPool payer
    { actionPoints := 1, resources := 3 }
  let (equipped, equipId) ← placeCard funded payer .arms equipment
  let (onChain, armorId) ← moveObj equipped equipId .combatChain .top false
  let (wornOnce, _) := applyEquipmentWear onChain armorId
  let (defendedAgain, armorAgain) ← moveObj wornOnce armorId .combatChain .top false
  let (wornOut, _) := applyEquipmentWear defendedAgain armorAgain
  let graveyard := Zone.player payer .graveyard
  let destroyed (state : GameState) := (state.zone graveyard).any fun id =>
    (state.cardDefOf? id).any (·.id == equipment.id)
  let paid ← runActions equipped [⟨.player payer, .activateAbility equipId 0 none⟩]
  let buffed ← runActions paid passBoth
  let attackWith (state : GameState) (card : CardDef) : Option (GameState × Nat) := do
    let (ready, id) ← placeInHand state payer card
    let announce : Action := ⟨.player payer, .playCard id⟩
    let defending ← runActions ready (announce :: (passBoth ++ passBoth))
    let finish := ⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth)
    let resolved ← runActions defending finish
    let link ← resolved.combat.bind CombatChain.activeLink?
    return (resolved, link.damageDealt)
  let (first, firstDamage) ← attackWith buffed crush
  let (second, secondDamage) ← attackWith first crush
  let (_, plainDamage) ← attackWith buffed plain
  let (_, expiredDamage) ← attackWith (buffed.expireEffects .thisTurn) crush
  return objEffectiveDefense wornOnce armorId == some 1 && destroyed wornOut &&
    destroyed paid && paid.activeEffects.isEmpty &&
    (paid.poolOf payer).resources == 0 && (paid.poolOf payer).actionPoints == 0 &&
    (buffed.poolOf payer).actionPoints == 1 && first.turn == second.turn &&
    [firstDamage, secondDamage, plainDamage, expiredDamage] == [7, 7, 5, 5]

#guard crushOnlyBonus == some true

end FabTest.CruGuardianSimulations
