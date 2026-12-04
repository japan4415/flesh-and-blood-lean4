module

import FabCards.EVR
import FabCards.DTD
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.DTD
meta import FabTest.CruSimulationFixtures

namespace FabTest.CountedModeCosts

open Fab FabCards FabTest.CruSimulationFixtures

private def blood := EVR.EVR_055_Y
private def lance := DTD.DTD_080_Y
private def copper := CRU.CRU_197
private def saber := CRU.CRU_079
private def light (name : String) : CardDef := {
  id := ⟨name⟩, front := {
    name, types := [.action], subtypes := [.attack]
    supertypes := [.talent .light], cost := some { actionPoints := 1 }, power := some 2, defense := some 2 } }
private def firstLight := light "First Light attack"
private def secondLight := light "Second Light attack"

private def start : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[blood, lance, copper, saber, firstLight, secondLight]⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((state.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 2 }

private def own (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def number (amount : Nat) : Action := own (.pickVariableResources (some amount))
private def mode (index : Nat) : Action := own (.pickMode index)
private def target (id : ObjId) : Action := own (.pickObjectTarget id)
private def material (id : ObjId) : Action := own (.pickShuffleCard (some id))
private def finishMaterials : Action := own (.pickShuffleCard none)

private def putCopper (s : GameState) : Option (GameState × ObjId) :=
  addObject s (.player payer .permanent) {
    kind := .token copper.id, owner := payer, controller := payer, timestamp := ⟨s.nextTimestamp⟩ } .top

private def copperModes : Option Bool := do
  let (s, spell) ← placeInHand start payer blood
  let (s, weapon) ← placeCard s payer .weapon saber
  let (s, first) ← putCopper s
  let (s, second) ← putCopper s
  let (s, third) ← putCopper s
  let initial ← runActions s [own (.playCard spell)]
  let choosing ← runActions initial [number 3, mode 0, mode 0]
  let targeted ← runActions choosing [mode 2, target weapon, target weapon, target weapon]
  let paid ← runActions targeted ([material first, material second, material third, finishMaterials] ++ passBoth)
  let attack ← runActions paid (own (.attackWeapon weapon) :: passBoth)
  let link ← attack.combat.bind CombatChain.activeLink?
  return blood.wfBool && !(legalActions initial).contains (number 4) &&
    !(legalActions choosing).contains (mode 0) && paid.zone (.player payer .permanent) == [] &&
    weaponAttackLimit paid paid.activeEffects payer weapon == 2 && linkAttackPower attack link == 4

private def putChain (s : GameState) (defn : CardDef) : Option (GameState × ObjId) :=
  addObject s .combatChain {
    kind := .card ⟨s.nextId⟩ defn.id, owner := payer, controller := payer, timestamp := ⟨s.nextTimestamp⟩ } .top

private def soulModes : Option Bool := do
  let (s, spell) ← placeInHand start payer lance
  let (s, old) ← putChain s firstLight
  let (s, current) ← putChain s secondLight
  let (s, first) ← placeCard s payer .soul firstLight
  let (s, second) ← placeCard s payer .soul secondLight
  let earlier : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent, attack := some old, attackLki := captureLki s old payer }
  let active : ChainLink := {
    linkId := ⟨2⟩, attacker := payer, defender := opponent, attack := some current, attackLki := captureLki s current payer }
  let s := { s with combat := some { step := .reaction, links := [active, earlier] } }
  let initial ← runActions s [own (.playCard spell)]
  let choosing ← runActions initial [number 2, mode 0]
  let firstTarget ← runActions choosing [mode 1, target current]
  let paid ← runActions firstTarget ([target current, material first, material second, finishMaterials] ++ passBoth)
  let link ← paid.combat.bind CombatChain.activeLink?
  let zero ← runActions initial ([number 0] ++ passBoth)
  return lance.wfBool && !(legalActions initial).contains (number 3) &&
    !(legalActions choosing).contains (mode 0) && (legalActions firstTarget).contains (target current) &&
    (legalActions firstTarget).contains (target old) &&
    (paid.zone (.player payer .soul)).isEmpty && (paid.zone (.player payer .banished)).length == 2 &&
    linkAttackPower paid link == 4 && (zero.zone (.player payer .soul)).length == 2

private def zeroModesWithoutLightAttack : Option Bool := do
  let (s, spell) ← placeInHand start payer lance
  let (s, attack) ← putChain s saber
  let (s, _) ← placeCard s payer .soul firstLight
  let link : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent, attack := some attack,
    attackLki := captureLki s attack payer }
  let s := { s with combat := some { step := .reaction, links := [link] } }
  let declared ← runActions s [own (.playCard spell)]
  let finished ← runActions declared (number 0 :: passBoth)
  return !(legalActions declared).contains (number 1) &&
    (finished.zone (.player payer .soul)).length == 1 &&
    (finished.zone (.player payer .banished)).isEmpty

#guard zeroModesWithoutLightAttack == some true

#guard copperModes == some true
#guard soulModes == some true

end FabTest.CountedModeCosts
