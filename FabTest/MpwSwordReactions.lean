module

import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.MpwSwordReactions

open Fab FabCards FabTest.CruSimulationFixtures

private def seconds := MPW.DDD_011_Y
private def backside := MPW.MPW_038_B
private def sword (goAgain : Bool) : CardDef := {
  id := ⟨if goAgain then "Mpw Extra Sword" else "Mpw Ordinary Sword"⟩, front := {
    name := "Fixture Sword", types := [.weapon], subtypes := [.sword, .oneHanded],
    power := some 2, keywords := if goAgain then [.goAgain] else [],
    abilities := [WTR.weaponAttackAbility 0] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[seconds, backside, sword false, sword true]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 5 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def done : Action := ⟨.player opponent, .defendDone⟩

private def boostOrdinal (prior : Nat) : Option Bool := do
  let (s, blade) ← placeCard { board with attacksThisTurn := List.replicate prior payer } payer .weapon (sword false)
  let (s, react) ← placeInHand s payer seconds
  let attacking ← runActions s (act (.attackWeapon blade) :: passBoth ++ passBoth)
  let reacting ← runActions attacking ([done] ++ passBoth)
  let link ← reacting.combat.bind CombatChain.activeLink?
  let target ← link.attack
  let changed ← runActions reacting ([act (.playCard react), act (.pickObjectTarget target)] ++ passBoth)
  let newLink ← changed.combat.bind CombatChain.activeLink?
  return seconds.wfBool && newLink.turnAttackOrdinal == prior + 1 &&
    linkAttackPower changed newLink == (if prior == 1 then 5 else 4)

private def earlierTarget (hasGoAgain : Bool) : Option Bool := do
  let (s, first) ← placeCard board payer .weapon (sword hasGoAgain)
  let (s, second) ← placeCard s payer .weapon (sword false)
  let (s, firstCopy) ← placeInHand s payer backside
  let (s, secondCopy) ← placeInHand s payer backside
  let attacking ← runActions s (act (.attackWeapon first) :: passBoth ++ passBoth)
  let landed ← runActions attacking ([done] ++ passBoth ++ passBoth ++ passBoth)
  let earlier ← landed.combat.bind CombatChain.activeLink?
  let target ← earlier.attack
  let subsequent ← runActions landed (act (.attackWeapon second) :: passBoth ++ passBoth)
  let reacting ← runActions subsequent ([done] ++ passBoth)
  let changed ← runActions reacting ([act (.playCard firstCopy), act (.pickObjectTarget target)] ++ passBoth ++
    [act (.playCard secondCopy), act (.pickObjectTarget target)] ++ passBoth)
  let chain ← changed.combat
  let previous ← chain.links.find? (·.attack == some target)
  let current ← chain.activeLink?
  return backside.wfBool && previous.linkId != current.linkId && linkAttackPower changed previous == 4 &&
    changed.activeEffects.countP (·.allowsWeaponAttack payer first) == (if hasGoAgain then 2 else 0) &&
    changed.activeEffects.countP (·.allowsWeaponAttack payer second) == 0

#guard [0, 1, 2].all fun prior => boostOrdinal prior == some true
#guard [false, true].all fun hasGoAgain => earlierTarget hasGoAgain == some true

end FabTest.MpwSwordReactions
