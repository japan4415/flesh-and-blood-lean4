module

import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.KayoBruteHeroes

open Fab FabCards FabTest.CruSimulationFixtures

private def strike : CardDef := {
  id := ⟨"Kayo attack fixture"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 5
    cost := some { actionPoints := 1 } } }

private def scavenge : CardDef := {
  id := ⟨"Kayo discard fixture"⟩
  front := {
    name := "Fixture Discard", types := [.instant], cost := some {}
    playEffect := some { body := .prim (.discardHand .controller) } } }

private def dagger : CardDef := {
  id := ⟨"Kayo dagger fixture"⟩
  front := { name := "Fixture Dagger", types := [.weapon], subtypes := [.dagger, .oneHanded], power := some 1 } }

private def hammer : CardDef := {
  id := ⟨"Kayo two-handed fixture"⟩
  front := { name := "Fixture Hammer", types := [.weapon], subtypes := [.hammer, .twoHanded], power := some 4 } }

private def might := TCC.TCC_105

private def board (hero : CardDef) : Option GameState := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[hero, strike, scavenge, dagger, hammer, might]⟩, active := some payer
    turn := 3, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  return (← placeCard s payer .hero hero).1

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def zones (hero : CardDef) : Option Bool := do
  let s ← board hero
  let (s, first) ← placeCard s payer .inventory dagger
  let (s, second) ← placeCard s payer .inventory dagger
  let (choosing, big) ← placeCard s payer .inventory hammer
  let (equipped, _) ← moveObj choosing first (.player payer .weapon)
  return hero.wfBool && choosing.weaponZoneCapacity payer == 1 &&
    loadoutEquipDest? choosing payer first == some (.player payer .weapon) &&
    (loadoutEquipDest? choosing payer big).isNone && (loadoutEquipDest? equipped payer second).isNone &&
    emptyWeaponZones equipped payer == 0 && decide (WeaponsValid s.cards [dagger.id] 1) &&
    !decide (WeaponsValid s.cards [hammer.id] 1)

private def attack (hero : CardDef) : Option Bool := do
  let s ← board hero
  let (s, held) ← placeInHand s payer strike
  let (s, enemy) ← placeInHand s opponent strike
  let (s, deckCard) ← placeCard s payer .deck strike
  let (s, graveCard) ← placeCard s payer .graveyard strike
  let (s, banishedCard) ← placeCard s payer .banished strike
  let played ← runActions s [act (.playCard held)]
  let stackCard ← (played.zone .stack).head?
  let attacked ← runActions played passBoth
  let link ← attacked.combat.bind CombatChain.activeLink?
  let value (state : GameState) (id : ObjId) := (state.characteristics id).bind (·.power)
  return [held, deckCard, graveCard, banishedCard].all (fun id => value s id == some 6) &&
    value s enemy == some 5 && (s.revealedObjectFace? deckCard).any (·.power == some 6) &&
    value played stackCard == some 6 && linkAttackPower attacked link == 5

private def discardBoth (hero : CardDef) : Option Bool := do
  let s ← board hero
  let (s, source) ← placeInHand s payer scavenge
  let (s, _) ← placeInHand s payer strike
  let (s, _) ← placeInHand s payer strike
  let discarded ← runActions s (act (.playCard source) :: passBoth)
  let resolved ← resolveSingleTrigger discarded
  return discarded.pendingTriggers.length == 1 && resolved.triggeredThisTurn.length == 1 &&
    resolved.discardedSixPowerThisTurn.contains payer &&
    controlledPermanentCount resolved payer might.id == 1

#guard zones HVY.HVY_001 == some true
#guard zones HVY.HVY_002 == some true
#guard attack HVY.HVY_001 == some true
#guard attack HVY.HVY_002 == some true
#guard discardBoth HVY.HVY_001 == some true
#guard discardBoth HVY.HVY_002 == some true

end FabTest.KayoBruteHeroes
