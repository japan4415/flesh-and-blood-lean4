module

import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.ChorusOfIronsong

open Fab FabCards FabTest.CruSimulationFixtures

private def chorus := DTD.DTD_208_Y
private def courage := DTD.DTD_232

private def sword (name : String) : CardDef := {
  id := ⟨"Chorus fixture " ++ name⟩
  front := {
    name, types := [.weapon], subtypes := [.sword, .oneHanded], power := some 3
    abilities := [WTR.weaponAttackAbility 0] } }

private def companion : CardDef := {
  id := ⟨"Chorus defense companion"⟩
  front := { name := "Fixture Block", types := [.block], defense := some 2 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[chorus, courage, companion] ++ cards⟩, active := some payer
    turn := 4, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 1, actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def attack (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (act (.attackWeapon id) :: passBoth ++ passBoth)

private def weaponBonus (name : String) : Option Bool := do
  let blade := sword name
  let different := sword "Fixture Other"
  let (s, chosen) ← placeCard (board [blade, different]) payer .weapon blade
  let (s, excluded) ← placeCard s payer .weapon different
  let (s, held) ← placeInHand s payer chorus
  let attacking ← attack s chosen
  let ready ← runActions attacking (defend .defendDone :: passBoth)
  let announcing ← runActions ready [act (.playCard held)]
  let resolved ← runActions announcing (act (.pickWeaponTarget chosen) :: passBoth)
  let link ← resolved.combat.bind CombatChain.activeLink?
  let covered := (execPrim resolved opponent chosen []
    (.preventNextDamage .controller (.const 6) .thisTurn (some .physical))).1
  let damaged ← runActions covered (passBoth ++ passBoth)
  return chorus.wfBool && (legalActions announcing).contains (act (.pickWeaponTarget chosen)) &&
    !(legalActions announcing).contains (act (.pickWeaponTarget excluded)) &&
    linkAttackPower resolved link == 4 && !linkDamagePreventable resolved link &&
    linkDamagePreventable (resolved.expireEffects .thisTurn) link && damaged.lifeOf opponent == 26

private def unity (withCompanion : Bool) : Option Bool := do
  let incoming := sword "Fixture Incoming"
  let (s, weapon) ← placeCard (board [incoming]) payer .weapon incoming
  let (s, together) ← placeInHand s opponent companion
  let (s, ally) ← placeInHand s opponent chorus
  let attacking ← attack s weapon
  let defenders := defend (.defendCard ally) ::
    (if withCompanion then [defend (.defendCard together)] else [])
  let blocked ← runActions attacking (defenders ++ [defend .defendDone])
  let finished ← if withCompanion then do
    let deciding ← resolveSingleTrigger blocked
    runActions deciding [defend (.pickMode 1), defend (.pickMode 0)]
    else some blocked
  return blocked.pendingTriggers.length == (if withCompanion then 1 else 0) &&
    controlledPermanentCount finished payer courage.id == (if withCompanion then 1 else 0) &&
    controlledPermanentCount finished opponent courage.id == 0

#guard weaponBonus "Dawnblade" == some true
#guard weaponBonus "Dawnblade, Resplendent" == some true
#guard unity false == some true
#guard unity true == some true

end FabTest.ChorusOfIronsong
