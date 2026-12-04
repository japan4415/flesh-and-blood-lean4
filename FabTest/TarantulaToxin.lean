module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.TarantulaToxin

open Fab FabCards FabTest.CruSimulationFixtures

private def toxin := HNT.HNT_015_R

private def dagger : CardDef := {
  id := ⟨"Tarantula dagger"⟩
  front := { name := "Fixture Dagger", types := [.weapon], subtypes := [.dagger, .oneHanded], power := some 2 } }

private def strike : CardDef := {
  id := ⟨"Tarantula strike"⟩
  front := { name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 3 } }

private def shield : CardDef := {
  id := ⟨"Tarantula shield"⟩, front := { name := "Fixture Shield", types := [.action], defense := some 4 } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def target (id : ObjId) : Action := act (.pickObjectTarget id)

private def scenario (mode : Nat) (removeDefender : Bool := false) : Option Bool := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[toxin, dagger, strike, shield]⟩, active := some payer
    turn := 3, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  let s := (s.setLife payer 30).setLife opponent 30
  let (s, weapon) ← placeCard s payer .weapon dagger
  let daggerLki := captureLki s weapon payer
  let (s, stabbing) ← addObject s .combatChain {
    kind := .attackProxy weapon (some daggerLki), owner := payer, controller := payer, timestamp := ⟨0⟩ }
  let (s, reaction) ← placeInHand s payer toxin
  let (s, strikeCard) ← placeInHand s payer strike
  let (s, strikeId) ← moveObj s strikeCard .combatChain
  let (s, blockedDagger) ← placeInHand s opponent shield
  let (s, blockedDagger) ← moveObj s blockedDagger .combatChain
  let (s, blockedStealth) ← placeInHand s opponent shield
  let (s, blockedStealth) ← moveObj s blockedStealth .combatChain
  let previous : ChainLink := {
    linkId := ⟨20⟩, attacker := payer, defender := opponent, attack := some stabbing
    attackSource := some weapon, attackLki := daggerLki, defending := [blockedDagger] }
  let active : ChainLink := {
    linkId := ⟨21⟩, attacker := payer, defender := opponent, attack := some strikeId
    attackLki := captureLki s strikeId payer, grantedKeywords := [.stealth], defending := [blockedStealth] }
  let s := { s with combat := some { links := [active, previous], step := .reaction } }
  let choices ← runActions s [act (.playCard reaction), act (.pickMode mode)]
  let afterFirst ← if mode == 1 then some choices else runActions choices [target stabbing]
  let stacked ← if mode == 0 then some afterFirst else runActions afterFirst [target blockedStealth]
  let waiting ← if removeDefender then
      (moveObj stacked blockedStealth (.player opponent .graveyard)).map Prod.fst
    else some stacked
  let resolved ← runActions waiting passBoth
  let links := (resolved.combat.map (·.links)).getD []
  let actual ← links[1]?
  let defense := if removeDefender then true else
    (resolved.characteristics blockedStealth).any (·.defense == some (if mode == 0 then 4 else 1))
  return toxin.wfBool && !(legalActions choices).contains (target strikeId) &&
    !(legalActions afterFirst).contains (target blockedDagger) &&
    actual.powerBonus == (if mode == 1 then 0 else 3) && defense

#guard scenario 0 == some true
#guard scenario 1 == some true
#guard scenario 2 == some true
#guard scenario 2 true == some true

end FabTest.TarantulaToxin
