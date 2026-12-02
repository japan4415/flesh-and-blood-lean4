module

import FabCards.RVD
import FabTest.CruSimulationFixtures
meta import FabCards.RVD
meta import FabTest.CruSimulationFixtures

namespace FabTest.RvdResplendentSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.RVD

private def board (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 40).setLife opponent 40).setPool payer { resources := 8, actionPoints := 5 }

private def beginAttack (s : GameState) (weapon : ObjId) : Option GameState :=
  runActions s (⟨.player payer, .attackWeapon weapon⟩ :: passBoth)

private def defend (s : GameState) : Option GameState :=
  runActions s passBoth

private def reactions (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: passBoth)

private def resolveAttack (s : GameState) : Option GameState :=
  runActions s (passBoth ++ passBoth)

private def otherSword : CardDef :=
  { id := ⟨"simulation-other-sword-resplendent"⟩
    front := { name := "Test other sword", types := [.weapon], subtypes := [.sword]
               power := some 2, abilities := [FabCards.WTR.weaponAttackAbility 1] } }

private def resplendent (onAttack otherFirst : Bool) : Option Bool := do
  let (withHero, hero) ← placeCard (board [DVR_001, DVR_002, DVR_008_Y, DVR_023_B, otherSword]) payer .hero DVR_001
  let (armed, weapon) ← placeCard withHero payer .weapon DVR_002
  let (withOther, other) ← placeCard armed payer .weapon otherSword
  let (holding, steelblade) ← placeInHand withOther payer DVR_008_Y
  let (withFlash, flash) ← placeInHand holding payer DVR_023_B
  let (ready, secondFlash) ← placeInHand withFlash payer DVR_023_B
  let afterOther ← if otherFirst then
      beginAttack ready other >>= defend >>= reactions >>= resolveAttack
    else some ready
  let prepared ← if onAttack then
      runActions (closeCombatChainStep afterOther).1 (⟨.player payer, .playCard steelblade⟩ :: passBoth)
    else some afterOther
  let declared ← beginAttack prepared weapon
  let prior ← declared.combat.bind CombatChain.activeLink?
  let gain ← if onAttack then some declared else do
    let reacting ← defend declared >>= reactions
    runActions reacting (⟨.player payer, .playCard flash⟩ :: passBoth)
  let [extra] ← some gain.pendingTriggers | none
  let link ← gain.combat.bind CombatChain.activeLink?
  let granted ← resolveSingleTrigger gain
  let attackAgain : Action := ⟨.player payer, .attackWeapon weapon⟩
  let firstResolved ← if onAttack then do
    let hit ← defend granted >>= reactions >>= fun s => runActions s passBoth
    resolveSingleTrigger hit >>= fun s => runActions s (passBoth ++ passBoth)
  else resolveAttack granted
  let second ← beginAttack firstResolved weapon
  let [power] ← some second.pendingTriggers | none
  let strengthened ← resolveSingleTrigger second
  let secondLink ← strengthened.combat.bind CombatChain.activeLink?
  let reactingAgain ← defend strengthened >>= reactions
  let gainedAgain ← runActions reactingAgain (⟨.player payer, .playCard secondFlash⟩ :: passBoth)
  let secondResolved ← if onAttack then do
    let hit ← runActions gainedAgain passBoth
    resolveSingleTrigger hit >>= fun s => runActions s (passBoth ++ passBoth)
  else resolveAttack gainedAgain
  let closed := (closeCombatChainStep secondResolved).1
  let expired := closed.expireEffects .thisTurn
  return extra.source == hero && power.source == weapon &&
    linkAttackPower declared prior == 2 && linkHasKeyword declared prior .goAgain == onAttack &&
    linkHasKeyword gain link .goAgain && !gain.activeEffects.any (·.allowsWeaponAttack payer weapon) &&
    granted.activeEffects.any (·.allowsWeaponAttack payer weapon) &&
    !granted.activeEffects.any (·.allowsWeaponAttack payer other) &&
    (legalActions firstResolved).contains attackAgain &&
    linkAttackPower strengthened secondLink == (if onAttack then 4 else 3) &&
    gainedAgain.pendingTriggers.isEmpty && gainedAgain.triggeredThisTurn.count (hero, 0) == 1 &&
    !secondResolved.activeEffects.any (·.allowsWeaponAttack payer weapon) &&
    !(legalActions secondResolved).contains attackAgain &&
    objEffectivePower closed weapon == some (if onAttack then 5 else 3) &&
    objEffectivePower expired weapon == some (if onAttack then 4 else 2) &&
    strengthened.weaponSourcesAttackedThisTurn.count weapon == 2 &&
    strengthened.weaponSourcesAttackedThisTurn.count other == (if otherFirst then 1 else 0)

#guard [true, false].all fun onAttack => [true, false].all fun otherFirst =>
  resplendent onAttack otherFirst == some true

private def denied (correctWeapon prohibited : Bool) : Option Bool := do
  let arm := if correctWeapon then DVR_002 else otherSword
  let (withHero, hero) ← placeCard (board [DVR_001, arm, DVR_023_B]) payer .hero DVR_001
  let (armed, weapon) ← placeCard withHero payer .weapon arm
  let (ready, flash) ← placeInHand armed payer DVR_023_B
  let paid ← runActions ready [⟨.player payer, .attackWeapon weapon⟩]
  let proxy ← (paid.zone .stack).head?
  let locked := if prohibited then
    { paid with layerMeta := paid.layerMeta.modify proxy.n (fun info => { info with attackGoAgainForbidden := true }) }
    else paid
  let attacking ← runActions locked passBoth
  let reacting ← defend attacking >>= reactions
  let settled ← runActions reacting (⟨.player payer, .playCard flash⟩ :: passBoth)
  let link ← settled.combat.bind CombatChain.activeLink?
  return linkHasKeyword settled link .goAgain == !prohibited &&
    !(settled.triggeredThisTurn.contains (hero, 0)) &&
    !settled.activeEffects.any (·.allowsWeaponAttack payer weapon)

#guard denied false false == some true
#guard denied true true == some true

end FabTest.RvdResplendentSimulations
