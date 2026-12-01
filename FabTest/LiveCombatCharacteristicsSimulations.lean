module

import FabCards.ARC
import FabCards.HNT
import FabCards.OUT
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ARC
meta import FabCards.HNT
meta import FabCards.OUT
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.LiveCombatCharacteristicsSimulations

open Fab FabTest.CruSimulationFixtures

private def sword := FabCards.WTR.WTR_115
private def actionCard := FabCards.WTR.WTR_203_R
private def reaction := FabCards.WTR.WTR_209_R
private def zap := FabCards.ARC.ARC_144_R

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { resources := 10, actionPoints := 2 }

private def play (p : PlayerId) (id : ObjId) : Action := ⟨.player p, .playCard id⟩

private def slotFor (gear : CardDef) : ZoneKind :=
  if gear.front.hasSubtype .head then .head
  else if gear.front.hasSubtype .chest then .chest
  else if gear.front.hasSubtype .arms then .arms else .legs

private def defense (gear : CardDef) (weaponAttack useReaction : Bool) : Option (Int × Int × Int) := do
  let attack := if weaponAttack then sword else actionCard
  let (s, id) ← placeCard (board [attack, gear, reaction]) payer (if weaponAttack then .weapon else .hand) attack
  let (s, react) ← placeInHand s payer reaction
  let (s, armor) ← placeCard s opponent (slotFor gear) gear
  let before ← objEffectiveDefense s armor
  let announce := if weaponAttack then ActionKind.attackWeapon id else .playCard id
  let defending ← runActions s (⟨.player payer, announce⟩ :: (passBoth ++ passBoth))
  let added ← runActions defending [⟨.player opponent, .defendCard armor⟩]
  let link ← added.combat.bind CombatChain.activeLink?
  let [defender] ← some link.defending | none
  let during ← objEffectiveDefense added defender
  let after ← if useReaction then
    runActions added ([⟨.player opponent, .defendDone⟩] ++ passBoth ++
      [play payer react, ⟨.player payer, .pickMode (if weaponAttack then 0 else 1)⟩])
    else some added
  let final ← objEffectiveDefense after defender
  return (before, during, final)

#guard [FabCards.HNT.HNT_216, FabCards.HNT.HNT_217, FabCards.HNT.HNT_218, FabCards.HNT.HNT_219].all
  fun gear => defense gear true false == some (1, 2, 2) && defense gear false false == some (1, 1, 1)

#guard [FabCards.HNT.HNT_192, FabCards.HNT.HNT_193, FabCards.HNT.HNT_194, FabCards.HNT.HNT_195].all
  fun gear => [false, true].all fun withWeapon =>
    defense gear withWeapon false == some (1, 1, 1) && defense gear withWeapon true == some (1, 1, 2)

private def guardedPower (card : CardDef) (modifier : Int) (actionDefense : Bool) : Option Bool := do
  let armor := FabCards.HNT.HNT_216
  let guard := if actionDefense then actionCard else armor
  let (s, attack) ← placeInHand (board [card, guard]) payer card
  let (s, defender) ← placeCard s opponent (if actionDefense then .hand else .head) guard
  let ready ← runActions s (play payer attack :: (passBoth ++ passBoth))
  let before ← ready.combat.bind CombatChain.activeLink?
  let guarded ← runActions ready [⟨.player opponent, .defendCard defender⟩]
  let after ← guarded.combat.bind CombatChain.activeLink?
  let base := card.front.power.getD 0
  return linkAttackPower ready before == base.toNat &&
    linkAttackPower guarded after == (base + if actionDefense then modifier else 0).toNat

#guard [FabCards.OUT.OUT_207_R, FabCards.OUT.OUT_208_Y, FabCards.OUT.OUT_209_B].all fun card =>
  [false, true].all fun byAction => guardedPower card 2 byAction == some true

#guard [FabCards.OUT.OUT_210_R, FabCards.OUT.OUT_211_Y, FabCards.OUT.OUT_212_B].all fun card =>
  [false, true].all fun byAction => guardedPower card (-2) byAction == some true

private def powerAfterArcane (card : CardDef) (withDamage : Bool) : Option Bool := do
  let (s, attack) ← placeInHand (board [card, zap]) payer card
  let (s, spell) ← placeInHand s payer zap
  let ready ← if withDamage then
    runActions s ([play payer spell, ⟨.player payer, .pickHeroTarget opponent⟩] ++ passBoth)
    else some s
  let attacked ← runActions ready (play payer attack :: passBoth)
  let link ← attacked.combat.bind CombatChain.activeLink?
  return linkAttackPower attacked link == (card.front.power.getD 0).toNat + if withDamage then 2 else 0

#guard [FabCards.ROS.ROS_134_R, FabCards.ROS.ROS_135_Y, FabCards.ROS.ROS_136_B].all fun card =>
  [false, true].all fun withDamage => powerAfterArcane card withDamage == some true

end FabTest.LiveCombatCharacteristicsSimulations
