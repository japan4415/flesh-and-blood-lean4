module

import FabCards.CRU
import FabCards.HVY
import FabCards.DYN
import FabCards.MON
import FabTest.CruSimulationFixtures
meta import FabCards.CRU
meta import FabCards.HVY
meta import FabCards.DYN
meta import FabCards.MON
meta import FabTest.CruSimulationFixtures

namespace FabTest.DefinedBasePropertySimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def cardWithCost (name : String) (cost : Option Nat) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], cost := cost.map (fun resources => { actionPoints := 1, resources }) } }

private def board (cards : List CardDef) (players : Nat := 2) : GameState :=
  let config := if players == 2 then GameConfig.ccDuel else { format := .upf, mode := .upf players }
  let state : GameState := {
    config, cards := ⟨cards⟩, active := some payer, turn := 5, phase := .actionPhase,
    turnOrder := allPlayers players, pending := [.priority payer 0] }
  ((state.setLife payer 25).setLife opponent 25).setPool payer { resources := 6, actionPoints := 2 }

private def mass : Option Bool := do
  let card := MON.MON_191_B
  let free := cardWithCost "Zero cost" (some 0)
  let expensive := cardWithCost "Two cost" (some 2)
  let costless := cardWithCost "No cost" none
  let opponentCost := cardWithCost "Opponent cost" (some 4)
  let (s, _) ← placeCard (board [card, free, expensive, costless, opponentCost]) payer .pitch free
  let (s, _) ← placeCard s payer .pitch free
  let (s, distinct) ← placeCard s payer .pitch expensive
  let (s, _) ← placeCard s payer .pitch costless
  let (s, _) ← placeCard s opponent .pitch opponentCost
  let (s, massId) ← placeCard s payer .banished card
  let face ← s.objectFace? massId
  let entered ← runActions s (⟨.player payer, .playCard massId⟩ :: passBoth)
  let link ← entered.combat.bind CombatChain.activeLink?
  let (fewer, _) ← moveObj entered distinct (.player payer .graveyard) .top false
  let active ← link.attack
  return face.power == some 4 && face.defense == some 4 &&
    linkAttackPower entered link == 4 && linkAttackPower fewer link == 2 &&
    objEffectiveDefense fewer active == some 2

#guard mass == some true

private def procession : Option Bool := do
  let card := DYN.DYN_216_R
  let shield := MON.MON_104
  let start := createTokens (createTokens (board [card, shield]) payer shield.id 2) opponent shield.id 1
  let own ← (start.zone (.player payer .permanent)).head?
  let (s, source) ← placeInHand start payer card
  let before ← s.objectFace? source
  let entered ← runActions s (⟨.player payer, .playCard source⟩ :: passBoth)
  let link ← entered.combat.bind CombatChain.activeLink?
  let removed := (destroyObject entered own).1
  return before.power == some 2 && linkAttackPower entered link == 2 &&
    linkAttackPower removed link == 1 && linkHasKeyword removed link .phantasm

#guard procession == some true

private def shouldBlock (card : CardDef) (slot : ZoneKind) : Option Bool := do
  let third : PlayerId := ⟨2⟩
  let fourth : PlayerId := ⟨3⟩
  let s := ((((board [card] 4).setLife payer 18).setLife opponent 21).setLife third 20).setLife fourth 18
  let (s, id) ← placeCard s payer slot card
  let atPar := s.setLife payer 20
  let ahead := atPar.setLife payer 23
  return objEffectiveDefense s id == some 2 && objEffectiveDefense atPar id == some 1 &&
    objEffectiveDefense ahead id == some 0

#guard [(HVY.HVY_202, .head), (HVY.HVY_203, .chest), (HVY.HVY_204, .arms),
    (HVY.HVY_205, .legs), (HVY.HVY_206, .weapon)].all
  fun (card, zone) => shouldBlock card zone == some true

private def plasma : Option Bool := do
  let card := CRU.CRU_101
  let (s, weapon) ← placeCard (board [card]) payer .weapon card
  let swing : Action := ⟨.player payer, .attackWeapon weapon⟩
  let load : Action := ⟨.player payer, .activateAbility weapon 2⟩
  let loaded ← runActions s (load :: passBoth)
  let ready := { loaded with boostsOnChain := [payer, opponent, payer] }
  let powered ← ready.objectFace? weapon
  let entered ← runActions ready (swing :: passBoth)
  let link ← entered.combat.bind CombatChain.activeLink?
  let id ← link.attackSource
  return !(legalActions s).contains swing && powered.power == some 3 &&
    (loaded.poolOf payer).resources == 4 &&
    (entered.obj? id).any (fun object => object.counterCount .steam == 0) &&
    linkAttackPower entered link == 3 && objEffectivePower s weapon == some 1

#guard plasma == some true

end FabTest.DefinedBasePropertySimulations
