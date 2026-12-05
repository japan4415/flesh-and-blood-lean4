module

import FabCards.FST
import FabCards.ROS
import FabCards.WTR
import FabTest.CruSimulationFixtures
meta import FabCards.FST
meta import FabCards.ROS
meta import FabCards.WTR
meta import FabTest.CruSimulationFixtures

namespace FabTest.FirstStrikeWeaponSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def lightning : CardDef :=
  { id := ⟨"fixture-weapon-lightning"⟩
    front := { name := "Fixture Lightning", types := [.instant], supertypes := [.talent .lightning] } }

private def pitchCard (earth : Bool) : CardDef :=
  let name := if earth then "Fixture Earth pitch" else "Fixture generic pitch"
  { id := ⟨name⟩
    front := {
      name, types := [.action], pitch := some 3
      supertypes := if earth then [.talent .earth] else [.generic] } }

private def damageCard (name : String) (body : Effect) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.instant], playEffect := some { body } } }

private def board (cards : List CardDef) (resources : Nat := 8) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, phase := .actionPhase, turn := 5
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def play (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (act (.playCard id) :: passBoth)

private def starFall (boost : Bool) : Option Bool := do
  let card := FST.AUR_002
  let (s, weapon) ← placeCard (board [card, lightning]) payer .weapon card
  let (s, response) ← placeInHand s payer lightning
  let attacking ← runActions s (act (.attackWeapon weapon) :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let ready ← if boost then play attacking response else some attacking
  let defending ← runActions ready passBoth
  let damage ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let result ← runActions damage passBoth
  let expected := if boost then 2 else 1
  return linkAttackPower attacking link == 1 && !linkHasKeyword attacking link .goAgain &&
    objEffectivePower ready weapon == some 1 && linkAttackPower ready link == expected &&
    linkHasKeyword ready link .goAgain == boost && result.lifeOf opponent == 30 - Int.ofNat expected &&
    (result.poolOf payer).resources == 7 && (result.poolOf payer).actionPoints == (if boost then 3 else 2)

#guard starFall false == some true
#guard starFall true == some true

private def redwood (pitchToAttack pitchEarth : Bool) : Option Bool := do
  let card := FST.TER_002
  let pitch := pitchCard pitchEarth
  let (s, weapon) ← placeCard (board [card, pitch] (if pitchToAttack then 0 else 3)) payer .weapon card
  let (s, candidate) ← placeCard s payer (if pitchToAttack then .hand else .pitch) pitch
  let announced ← runActions s [act (.attackWeapon weapon)]
  let paid ← if pitchToAttack then runActions announced [act (.pitchCard candidate)] else some announced
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  let pitched ← (attacking.zone (.player payer .pitch)).head?
  let (moved, _) ← moveObj attacking pitched (.player payer .hand)
  let expected := if pitchToAttack && pitchEarth then 4 else 3
  let gains := sourceWeaponAttackPowerChanges attacking link
  return (paid.poolOf payer).resources == 0 && objEffectivePower attacking weapon == some 3 &&
    gains.map Prod.snd == (if pitchToAttack && pitchEarth then [1] else []) &&
    gains.all (fun (key, _) => key.1 == weapon && key.2.2 % 2 == 1) &&
    linkAttackPower attacking link == expected && linkAttackPower moved link == expected &&
    link.pitchedForPlay.any (fun face => face.supertypes.contains (.talent .earth)) == (pitchToAttack && pitchEarth)

#guard [false, true].all fun pitchToAttack => [false, true].all fun pitchEarth =>
  redwood pitchToAttack pitchEarth == some true

private def secondStrike (card : CardDef) (amount : Nat) (action : CardDef) (qualifies : Bool) : Option Bool := do
  let (s, casting) ← placeInHand (board [card, action]) payer card
  let (s, response) ← placeInHand s payer action
  let triggering ← runActions s (act (.playCard casting) :: passBoth)
  let [trigger] := triggering.pendingTriggers | none
  let stacked ← runActions triggering [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let ready ← play stacked response
  let resolved ← runActions ready passBoth
  let link ← resolved.combat.bind CombatChain.activeLink?
  return (triggering.damageDealtThisTurn payer == 0) &&
    linkAttackPower resolved link == amount + (if qualifies then 1 else 0) &&
    linkHasKeyword resolved link .goAgain == qualifies

#guard [(ROS.ROS_101_R, 3), (ROS.ROS_102_Y, 2), (ROS.ROS_103_B, 1)].all fun (card, base) =>
  let damage := damageCard "Fixture positive damage" (.prim (.dealDamage .generic .opposingHero (.const 1)))
  let loss := damageCard "Fixture life loss" (.prim (.loseLife .opposingHero (.const 1)))
  secondStrike card base damage true == some true && secondStrike card base loss false == some true

private def flourishRedwood (earth : Bool) : Option Bool := do
  let hammer := FST.TER_002
  let flourish := FST.TER_017_Y
  let pitch := pitchCard earth
  let (s, weapon) ← placeCard (board [hammer, flourish, pitch] 0) payer .weapon hammer
  let (s, spell) ← placeInHand s payer flourish
  let (s, payment) ← placeInHand s payer pitch
  let ready ← play s spell
  let paid ← runActions ready [act (.attackWeapon weapon), act (.pitchCard payment)]
  let [layer] := paid.zone .stack | none
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  let lock : ContinuousEffect := {
    id := attacking.nextTimestamp, source := weapon, controller := payer, target := .obj weapon
    op := .loseAllAbilities, duration := .thisTurn, timestamp := ⟨attacking.nextTimestamp⟩ }
  let blanked := recordCombatStatGain attacking { attacking with activeEffects := lock :: attacking.activeEffects } []
  let restored := recordCombatStatGain blanked
    { blanked with activeEffects := blanked.activeEffects.filter (·.id != lock.id) } []
  let blankLink ← blanked.combat.bind CombatChain.activeLink?
  let restoredLink ← restored.combat.bind CombatChain.activeLink?
  let stillWaiting := attacking.activeEffects.any (·.op == .improveAttackPowerGain 3 true)
  return objEffectivePower paid layer == some (if earth then 7 else 3) &&
    paid.activeEffects.any (·.op == .improveAttackPowerGain 3 true) == !earth &&
    objEffectivePower attacking weapon == some 3 && stillWaiting == !earth &&
    linkAttackPower attacking link == (if earth then 7 else 3) &&
    linkAttackPower blanked blankLink == 3 &&
    linkAttackPower restored restoredLink == (if earth then 4 else 3)

#guard flourishRedwood true == some true
#guard flourishRedwood false == some true

private def flourishAnothos : Option Bool := do
  let hammer := WTR.WTR_040
  let flourish := FST.TER_017_Y
  let response := WTR.WTR_123_R
  let firstPitch := WTR.WTR_189_Y
  let secondPitch := WTR.WTR_190_B
  let (s, weapon) ← placeCard (board [hammer, flourish, response, firstPitch, secondPitch] 3) payer .weapon hammer
  let (s, _) ← placeCard s payer .pitch firstPitch
  let (s, card) ← placeInHand s payer flourish
  let (s, reaction) ← placeInHand s payer response
  let (s, payment) ← placeInHand s payer secondPitch
  let ready ← play s card
  let defending ← runActions ready (act (.attackWeapon weapon) :: passBoth ++ passBoth)
  let reacting ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let paying ← runActions reacting [act (.playCard reaction)]
  let paid ← runActions paying [act (.pitchCard payment)]
  let applied ← runActions paid passBoth
  let before ← reacting.combat.bind CombatChain.activeLink?
  let reflected ← paid.combat.bind CombatChain.activeLink?
  let final ← applied.combat.bind CombatChain.activeLink?
  let waiting (state : GameState) := state.activeEffects.any (·.op == .improveAttackPowerGain 3 true)
  return linkAttackPower reacting before == 4 && objEffectivePower paid weapon == some 6 &&
    linkAttackPower paid reflected == 6 && waiting paid && !waiting applied &&
    linkAttackPower applied final == 13

#guard flourishAnothos == some true

end FabTest.FirstStrikeWeaponSimulations
