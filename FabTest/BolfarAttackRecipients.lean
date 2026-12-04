module

import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.BolfarAttackRecipients

open Fab FabCards FabTest.CruSimulationFixtures

private def third : PlayerId := ⟨2⟩

private def setup (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := { format := .upf, mode := .upf 3 }, cards := ⟨cards⟩, active := some payer,
    turn := 7, phase := .actionPhase, turnOrder := [payer, opponent, third], pending := [.priority payer 0] }
  (((s.setLife payer 20).setLife opponent 20).setLife third 20).setPool payer { actionPoints := 2, resources := 3 }

private def act (kind : ActionKind) (player : PlayerId := payer) : Action := ⟨.player player, kind⟩

private def passAll : List Action := [act .pass, act .pass opponent, act .pass third]

private def combat (chooseExtra : Bool) (grantCrush : Bool := false) : Option Bool := do
  let hero := MPG.SMP_001
  let dent := MPG.MPG_020_B
  let strike : CardDef := {
    id := ⟨"Bolfar Test Crush"⟩
    front := {
      name := "Bolfar Test Crush", types := [.action], subtypes := [.attack],
      cost := some { actionPoints := 1 }, power := some 4, supertypes := [.class_ .guardian],
      keywords := if grantCrush then [.goAgain] else [.crush, .goAgain] } }
  let ordinary := { strike with
    id := ⟨"Bolfar Test Ordinary"⟩
    front := { strike.front with name := "Bolfar Test Ordinary", keywords := [.goAgain] } }
  let (s, heroId) ← placeCard (setup [hero, strike, ordinary, dent]) payer .hero hero
  let (s, crush) ← placeInHand s payer strike
  let (s, normal) ← placeInHand s payer ordinary
  let (s, grant) ← placeInHand s payer dent
  let armed ← runActions s (act (.activateAbility heroId 1) :: passAll)
  let ordinaryTarget ← runActions armed [act (.playCard normal), act (.pickHeroTarget opponent)]
  let normalOptions := legalActions ordinaryTarget
  let prepared ← if grantCrush then runActions armed (act (.playCard grant) :: passAll) else some armed
  let choose ← runActions prepared [act (.playCard crush), act (.pickHeroTarget opponent)]
  let options := legalActions choose
  let choice := if chooseExtra then act (.pickHeroTarget third) else act .pass
  let ready ← runActions choose [choice]
  let attacking ← runActions ready passAll
  let link ← attacking.combat.bind CombatChain.activeLink?
  return hero.wfBool && (armed.obj? heroId).any (!·.tapped) &&
    (armed.poolOf payer).resources == 0 && (armed.poolOf payer).actionPoints == 2 &&
    !(normalOptions.contains (act (.pickHeroTarget third))) && options.contains (act .pass) &&
    options.contains (act (.pickHeroTarget third)) && !(options.contains (act (.pickHeroTarget opponent))) &&
    link.attackRecipient == some (.hero opponent) &&
    link.additionalAttackRecipients == (if chooseExtra then [.hero third] else []) &&
    !(attacking.activeEffects.any fun effect => match effect.target with | .nextAttackCard _ => true | _ => false)

#guard combat true == some true
#guard combat false == some true
#guard combat true true == some true

private def weapons : Option Bool := do
  let hero := MPG.SMP_001
  let sword : CardDef := {
    id := ⟨"Bolfar Test Sword"⟩
    front := { name := "Bolfar Test Sword", types := [.weapon], subtypes := [.sword, .oneHanded] } }
  let shield : CardDef := {
    id := ⟨"Bolfar Test Shield"⟩
    front := { name := "Bolfar Test Shield", types := [.equipment], subtypes := [.offHand], defense := some 1 } }
  let (s, _) ← placeCard (setup [hero, sword, shield]) payer .hero hero
  let (s, weapon) ← placeCard s payer .inventory sword
  let (s, offhand) ← placeCard s payer .inventory shield
  return s.forbidsWeaponEquip payer && (loadoutEquipDest? s payer weapon).isNone &&
    loadoutEquipDest? s payer offhand == some (.player payer .weapon) &&
    !equipmentFitsSlot s payer weapon .weapon && equipmentFitsSlot s payer offhand .weapon &&
    emptyWeaponZones s payer == 0

#guard weapons == some true

end FabTest.BolfarAttackRecipients
