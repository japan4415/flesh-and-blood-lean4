module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.FreshFromForge

open Fab FabCards FabTest.CruSimulationFixtures

private def forge := IAR.IAR_255_R

private def weapon (name : String) (kind : Subtype) : CardDef := {
  id := ⟨"Fresh from the Forge fixture " ++ name⟩
  front := {
    name, types := [.weapon], subtypes := [kind, .oneHanded]
    power := some 2, abilities := [WTR.weaponAttackAbility 0] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def counters (s : GameState) (id : ObjId) : Nat :=
  (s.obj? id).map (·.counterCount .plusOnePower) |>.getD 0

private def prepared : Option (GameState × ObjId × ObjId × ObjId) := do
  let dagger := weapon "Fixture Dagger" .dagger
  let sword := weapon "Fixture Sword" .sword
  let s : GameState := {
    config := .ccDuel, cards := ⟨[forge, dagger, sword]⟩, active := some payer
    turn := 4, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, stab) ← placeCard s payer .weapon dagger
  let (s, unused) ← placeCard s payer .weapon dagger
  let (s, offKind) ← placeCard s opponent .weapon sword
  let (s, card) ← placeInHand s payer forge
  let attack ← runActions s (act (.attackWeapon stab) :: passBoth ++ passBoth)
  let reactions ← runActions attack (⟨.player opponent, .defendDone⟩ :: passBoth)
  let forged ← runActions reactions (act (.playCard card) :: passBoth)
  return (forged, stab, unused, offKind)

private def weaponHit (pay : Bool) : Option Bool := do
  let (forged, stab, unused, offKind) ← prepared
  let onHit ← runActions forged passBoth
  let offered ← resolveSingleTrigger onHit
  let resolved ← runActions offered [act (.pickMay pay)]
  return forge.wfBool && counters forged stab == 1 && counters forged unused == 1 && counters forged offKind == 0 &&
    onHit.lifeOf opponent == 27 && (legalActions offered).contains (act (.pickMay true)) &&
    counters resolved stab == (if pay then 0 else 1) && counters resolved unused == 1 &&
    isPlayerMarked resolved opponent == pay

private def flicked : Option Bool := do
  let (forged, stab, unused, _) ← prepared
  let (remaining, hits) := firstDelayedFlickedDaggerHits forged
    [.flickedDaggerHit payer opponent unused, .flickedDaggerHit payer opponent stab] forged.delayedTriggers
  let [(hit, false)] := hits | none
  return !remaining.any (fun delayed => match delayed.watch with | .attackHitThisTurn .. => true | _ => false) &&
    hit.effect == .prim (.removeWeaponCounter (.declared unused) .plusOnePower none true
      (some (.seated opponent, .markHero)))

#guard weaponHit true == some true
#guard weaponHit false == some true
#guard flicked == some true

end FabTest.FreshFromForge
