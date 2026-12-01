module

import FabCards.HVY
import FabCards.MON
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.MON
meta import FabTest.CruSimulationFixtures

namespace FabTest.AllyAttackActivationSimulations

open Fab FabTest.CruSimulationFixtures

private def sword := FabCards.WTR.WTR_115
private def soulCard := FabCards.WTR.WTR_203_R
private def ursur := FabCards.MON.MON_220
private def sellsword := FabCards.HVY.HVY_134

private def board : GameState :=
  let state : GameState :=
    { config := .ccDuel, cards := ⟨[sword, soulCard, ursur, sellsword]⟩, active := some payer,
      turn := 11, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((state.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 2, resources := 4 }

private def activate (id : ObjId) : Action := ⟨.player payer, .activateAbility id 0⟩

private def ursurAttack (heroHasSoul aimAtHero : Bool) : Option Bool := do
  let (s, ally) ← addObject board (.player payer .permanent)
    { kind := .token ursur.id, owner := payer, controller := payer, life := ursur.front.life, timestamp := ⟨0⟩ } .top
  let s ← if heroHasSoul then
    (placeCard s opponent .soul soulCard).map Prod.fst else some s
  let (s, allyTarget) ← addObject s (.player opponent .permanent)
    { kind := .token sellsword.id, owner := opponent, controller := opponent, life := sellsword.front.life, timestamp := ⟨0⟩ } .top
  let choice : ActionKind := if aimAtHero then .pickHeroTarget opponent else .pickObjectTarget allyTarget
  let announced ← runActions s [activate ally, ⟨.player payer, choice⟩]
  let attacking ← runActions announced (passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (legalActions s).contains (activate ally) &&
    (announced.poolOf payer).actionPoints == 1 && (announced.poolOf payer).resources == 4 &&
    attacking.locate ally == some .combatChain && link.attackSource == some ally &&
    linkAttackPower attacking link == 6 &&
    linkHasKeyword attacking link .goAgain == (heroHasSoul && aimAtHero) &&
    !attacking.weaponAttackersThisTurn.contains payer

#guard ursurAttack true true == some true
#guard ursurAttack false true == some true
#guard ursurAttack true false == some true

private def sellswordAttack : Option Bool := do
  let (s, ally) ← addObject board (.player payer .permanent)
    { kind := .token sellsword.id, owner := payer, controller := payer, life := sellsword.front.life, timestamp := ⟨0⟩ } .top
  let (s, weapon) ← placeCard s payer .weapon sword
  let opposeOnly := { s with weaponAttackersThisTurn := [opponent] }
  let attackWeapon : Action := ⟨.player payer, .attackWeapon weapon⟩
  let weaponLink ← runActions s ([attackWeapon] ++ passBoth ++ passBoth ++
    [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth ++ passBoth)
  let attackReady := (legalActions weaponLink).contains (activate ally)
  let paid ← runActions weaponLink [activate ally]
  let entered ← runActions paid (passBoth ++ passBoth)
  let link ← entered.combat.bind CombatChain.activeLink?
  let settled ← runActions entered ([⟨.player opponent, .defendDone⟩] ++
    passBoth ++ passBoth ++ passBoth ++ passBoth)
  return !(legalActions s).contains (activate ally) &&
    !(legalActions opposeOnly).contains (activate ally) && attackReady &&
    (paid.poolOf payer).resources + 1 == (weaponLink.poolOf payer).resources &&
    link.attackSource == some ally && linkAttackPower entered link == 3 &&
    linkHasKeyword entered link .goAgain && settled.locate ally == some (.player payer .permanent) &&
    !(legalActions settled).contains (activate ally)

#guard sellswordAttack == some true


private def sourceDisappears (afterEntry : Bool) : Option Bool := do
  let (s, ally) ← addObject board (.player payer .permanent)
    { kind := .token ursur.id, owner := payer, controller := payer, life := ursur.front.life, timestamp := ⟨0⟩ } .top
  let paid ← runActions s [activate ally]
  let (before, resume) ← if afterEntry then do
    let attacking ← runActions paid (passBoth ++ passBoth)
    let reacting ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth)
    some (reacting, passBoth)
  else some (paid, passBoth)
  let removed := (destroyObject before ally).1
  let settled ← runActions removed resume
  return settled.combat.isNone && settled.lifeOf opponent == 25 &&
    (settled.poolOf payer).actionPoints == 1 && (settled.zone .stack).isEmpty &&
    (settled.zone .combatChain).isEmpty

#guard sourceDisappears false == some true
#guard sourceDisappears true == some true

end FabTest.AllyAttackActivationSimulations
