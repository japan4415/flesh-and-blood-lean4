module

import FabCards.CRU
import FabCards.HNT
import FabCards.MON
import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.CRU
meta import FabCards.HNT
meta import FabCards.MON
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.AttackKindHistorySimulations

open Fab FabTest.CruSimulationFixtures

private def ordinary := FabCards.WTR.WTR_203_R

private def weapon : CardDef :=
  { id := ⟨"history-sword"⟩
    front :=
      { name := "Fixture sword", types := [.weapon], subtypes := [.oneHanded, .sword], power := some 2,
        abilities := [.activated .action false { actionPoints := 1 } [] none false { body := .prim .weaponAttack }] } }

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, ordinary, weapon]⟩
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase,
      pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 10, resources := 10 }

private def play (p : PlayerId) (id : ObjId) : Action := ⟨.player p, .playCard id⟩

private def fixedHistory (card : CardDef) (earlier : Bool) : Option Bool := do
  let (s, blade) ← placeCard (board card) payer .weapon weapon
  let (s, regular) ← placeInHand s payer ordinary
  let action := if earlier then Action.mk (.player payer) (.attackWeapon blade) else play payer regular
  let declared ← runActions s [action]
  let attacking ← runActions declared passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  return declared.weaponAttackersThisTurn.isEmpty && declared.attackCardAttackersThisTurn.isEmpty &&
    attacking.weaponAttackersThisTurn == (if earlier then [payer] else []) &&
    attacking.attackCardAttackersThisTurn == (if earlier then [] else [payer]) &&
    link.attacker == payer

#guard fixedHistory FabCards.MON.MON_116_R true == some true
#guard fixedHistory FabCards.MON.MON_116_R false == some true

private def bringNext (card : CardDef) (hadWeapon hadAttack : Bool) :
    Option (GameState × ObjId × ObjId) := do
  let (s, sword) ← placeCard (board card) payer .weapon weapon
  let (s, support) ← placeInHand s payer card
  let (s, plain) ← placeInHand s payer ordinary
  let s := { s with
    weaponAttackersThisTurn := if hadWeapon then [payer] else [opponent],
    attackCardAttackersThisTurn := if hadAttack then [payer] else [opponent] }
  let resolved ← runActions s (play payer support :: passBoth)
  return (resolved, sword, plain)

private def buff (card : CardDef) (earlier : Bool) (weaponDelta regularDelta : Nat)
    (goAgain dominate : Bool) : Option Bool := do
  let (prepared, sword, plain) ← bringNext card earlier false
  let swordAttack ← runActions prepared (⟨.player payer, .attackWeapon sword⟩ :: passBoth)
  let plainAttack ← runActions prepared (play payer plain :: passBoth)
  let swordLink ← swordAttack.combat.bind CombatChain.activeLink?
  let plainLink ← plainAttack.combat.bind CombatChain.activeLink?
  return linkAttackPower swordAttack swordLink == 2 + weaponDelta &&
    linkAttackPower plainAttack plainLink == 4 + regularDelta &&
    linkHasKeyword plainAttack plainLink .goAgain == false &&
    linkHasKeyword plainAttack plainLink .dominate == dominate &&
    (swordLink.grantedKeywords.contains .goAgain) == goAgain &&
    linkHasKeyword swordAttack swordLink .dominate == dominate

#guard [(FabCards.CRU.CRU_091_R, 3), (FabCards.CRU.CRU_092_Y, 2), (FabCards.CRU.CRU_093_B, 1)].all
  fun (card, amount) => buff card false 0 0 true false == some true &&
    buff card true amount amount true false == some true

#guard [(FabCards.CRU.CRU_094_R, 3), (FabCards.CRU.CRU_095_Y, 2), (FabCards.CRU.CRU_096_B, 1)].all
  fun (card, amount) => buff card false amount 0 false false == some true &&
    buff card true amount 0 false true == some true

#guard [(FabCards.MON.MON_116_R, 4), (FabCards.MON.MON_117_Y, 3), (FabCards.MON.MON_118_B, 2)].all
  fun (card, amount) => buff card false 0 0 false false == some true &&
    buff card true amount amount false false == some true

private def dual (weaponBefore attackBefore : Bool) : Option Bool := do
  let (prepared, sword, plain) ← bringNext FabCards.HNT.HNT_223_Y weaponBefore attackBefore
  let weaponGame ← runActions prepared (⟨.player payer, .attackWeapon sword⟩ :: passBoth)
  let cardGame ← runActions prepared (play payer plain :: passBoth)
  let weaponLink ← weaponGame.combat.bind CombatChain.activeLink?
  let cardLink ← cardGame.combat.bind CombatChain.activeLink?
  return linkAttackPower weaponGame weaponLink == 2 + (if attackBefore then 3 else 0) &&
    linkAttackPower cardGame cardLink == 4 + (if weaponBefore then 3 else 0)

#guard [false, true].all fun a => [false, true].all fun b => dual a b == some true

private def rest (earlier : Bool) : Option Bool := do
  let card := FabCards.MPW.MPW_067_Y
  let (s, id) ← placeInHand (board card) payer card
  let (s, _) ← placeCard s payer .deck ordinary
  let ready := { s with weaponAttackersThisTurn := if earlier then [payer] else [opponent] }
  if !earlier then return !(legalActions ready).contains (play payer id)
  let installed ← runActions ready (play payer id :: passBoth)
  let start := { installed with
    turn := installed.turn + 1
    phase := .startPhase
    pending := [.startPhaseWork payer, .priority payer 0] }
  let (started, _) ← (advance 64 start []).toOption
  let [trig] := started.pendingTriggers | none
  let resolved ← runActions started ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trig.id⟩] ++ passBoth)
  return controlledPermanentCount installed payer card.id == 1 &&
    controlledPermanentCount resolved payer card.id == 0 &&
    (resolved.zone (.player payer .hand)).length == 1

#guard rest false == some true
#guard rest true == some true

private def dodgers (earlier : Bool) : Option Bool := do
  let card := FabCards.MPW.MPW_139
  let (s, id) ← placeCard (board card) payer .legs card
  let ready := { s with weaponAttackersThisTurn := if earlier then [opponent] else [] }
  let use : Action := ⟨.player payer, .activateAbility id 0⟩
  if !earlier then return !(legalActions ready).contains use
  let resolved ← runActions ready (use :: passBoth)
  let (damaged, _) := applyDamageWithPrevention resolved payer .physical 3
  return !((resolved.zone (.player payer .legs)).contains id) && damaged.lifeOf payer == 28

#guard dodgers false == some true
#guard dodgers true == some true

end FabTest.AttackKindHistorySimulations
