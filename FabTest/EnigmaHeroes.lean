module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.EnigmaHeroes

open Fab FabCards FabTest.CruSimulationFixtures

private def other : CardDef :=
  { id := ⟨"Enigma fixture Aura"⟩, front :=
    { name := "Fixture Aura", types := [.action], subtypes := [.aura], supertypes := [.class_ .illusionist] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def shieldAttack (hero : CardDef) : Option Bool := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[hero, MON.MON_104, MON.MON_088, other]⟩, active := some payer
    phase := .actionPhase, turn := 4, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((s.setLife payer 20).setLife opponent 20).setPool payer { chi := 3, resources := 5, actionPoints := 1 }
  let (s, identity) ← placeCard s payer .hero hero
  let (s, _) ← placeCard s payer .weapon MON.MON_088
  let (s, unrelated) ← placeCard s payer .permanent other
  let ability := act (.activateAbility identity 1 none none)
  let made ← runActions s (ability :: passBoth)
  let first ← (made.zone (.player payer .permanent)).find? fun id =>
    (made.cardDefOf? id).any (·.id == MON.MON_104.id)
  let available := createTokens made payer MON.MON_104.id 1
  let second ← (available.zone (.player payer .permanent)).find? fun id =>
    id != first && (available.cardDefOf? id).any (·.id == MON.MON_104.id)
  let unnamed : GameState := { available with activeEffects := [
    { id := 0, source := identity, controller := payer, target := .player payer,
      op := .loseOwnedNames, duration := .thisTurn, timestamp := ⟨0⟩ } ] }
  let paid ← runActions available [act (.attackWeapon first)]
  let negated := { paid with pending := [.priority payer 0], combat := none }
  let negated := (negated.zone .stack).foldl removeNonPhysObj negated
  return (made.obj? first).any (fun shield => shield.plusPowerCounters == 1) &&
    (made.poolOf payer).chi == 0 &&
    !(legalActions (made.setPool payer { chi := 3, actionPoints := 1 })).contains ability &&
    nextWeaponAttackResourceCost available payer unrelated 3 == 3 &&
    nextWeaponAttackResourceCost available payer first 3 == 2 &&
    nextWeaponAttackResourceCost unnamed payer first 3 == 3 &&
    (paid.poolOf payer).resources == 3 &&
    paid.paidWeaponAttackNamesThisTurn.contains (payer, "Spectral Shield") &&
    nextWeaponAttackResourceCost negated payer second 3 == 3

#guard MST.MST_025.wfBool && MST.MST_026.wfBool
#guard shieldAttack MST.MST_025 == some true
#guard shieldAttack MST.MST_026 == some true

end FabTest.EnigmaHeroes
