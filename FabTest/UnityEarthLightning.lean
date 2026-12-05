module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.UnityEarthLightning

open Fab FabCards FabTest.CruSimulationFixtures

private def companion : CardDef := {
  id := ⟨"Unity fixture attack"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 3, defense := some 2
    cost := some { actionPoints := 1 } } }

private def armor : CardDef := {
  id := ⟨"Unity fixture armor"⟩
  front := { name := "Fixture Armor", types := [.equipment], subtypes := [.chest], defense := some 1 } }

private def weapon : CardDef := {
  id := ⟨"Unity fixture sword"⟩
  front := {
    name := "Fixture Sword", types := [.weapon], subtypes := [.sword, .oneHanded], power := some 3
    abilities := [WTR.weaponAttackAbility 0] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[companion, armor, weapon, ELE.ELE_109, ELE.ELE_110, DTD.DTD_196_B, DTD.DTD_198_Y]⟩
    active := some payer, turn := 3, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def anthem : Option Bool := do
  let (s, spell) ← placeInHand board payer DTD.DTD_196_B
  let (s, incoming) ← placeInHand s payer companion
  let ready ← runActions s (act (.playCard spell) :: passBoth)
  let attacking ← runActions ready (act (.playCard incoming) :: passBoth ++ passBoth)
  return (ready.poolOf payer).actionPoints == 1 && activeAttackPower? attacking == some 4

private def lightning (attackWithWeapon handDefenders : Bool) : Option Bool := do
  let (s, spell) ← placeInHand board payer DTD.DTD_198_Y
  let (s, incoming) ← if attackWithWeapon then placeCard s payer .weapon weapon else placeInHand s payer companion
  let (s, first) ← if handDefenders then placeInHand s opponent companion else placeCard s opponent .chest armor
  let (s, second) ← placeInHand s opponent companion
  let ready ← runActions s (act (.playCard spell) :: passBoth)
  let declaring := if attackWithWeapon then ActionKind.attackWeapon incoming else .playCard incoming
  let attacking ← runActions ready (act declaring :: passBoth ++ passBoth)
  let choices := if handDefenders then [defend (.defendCard first), defend (.defendCard second)]
    else [defend (.defendCard first)]
  let defended ← runActions attacking (choices ++ [defend .defendDone])
  let resolved ← if handDefenders then resolveSingleTrigger defended else some defended
  return (ready.poolOf payer).actionPoints == 1 &&
    defended.pendingTriggers.length == (if handDefenders then 1 else 0) &&
    resolved.lifeOf opponent == (if handDefenders then 29 else 30)

private def unity (card : CardDef) (token : CardDef) (extra : Bool) : Option Bool := do
  let (s, incoming) ← placeInHand board payer companion
  let (s, unityCard) ← placeInHand s opponent card
  let (s, friend) ← placeInHand s opponent companion
  let attacking ← runActions s (act (.playCard incoming) :: passBoth ++ passBoth)
  let choices := if extra then [defend (.defendCard unityCard), defend (.defendCard friend)]
    else [defend (.defendCard unityCard)]
  let defended ← runActions attacking (choices ++ [defend .defendDone])
  let resolved ← if !extra then some defended else do
    let choosing ← resolveSingleTrigger defended
    runActions choosing [defend (.pickMode 1), defend (.pickMode 0)]
  return card.wfBool && defended.pendingTriggers.length == (if extra then 1 else 0) &&
    controlledPermanentCount resolved payer token.id == (if extra then 1 else 0) &&
    controlledPermanentCount resolved opponent token.id == 0

#guard anthem == some true
#guard [false, true].all fun weaponAttack =>
  [false, true].all fun handDefenders => lightning weaponAttack handDefenders == some true
#guard [false, true].all fun extra => unity DTD.DTD_196_B ELE.ELE_109 extra == some true &&
  unity DTD.DTD_198_Y ELE.ELE_110 extra == some true

end FabTest.UnityEarthLightning
