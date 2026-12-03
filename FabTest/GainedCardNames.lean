module

import FabCards.HNT
import FabCards.OUT
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.OUT
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.GainedCardNames

open Fab FabCards FabTest.CruSimulationFixtures

private def attackWithName (name : String) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := [.attack], power := some 3, defense := some 3
      keywords := [.goAgain], cost := some { actionPoints := 1 } } }

private def headJab := attackWithName "Head Jab"
private def prior := attackWithName "Fixture Gustwave"
private def nearMatch := attackWithName "Fixture Gustwaveberry"
private def mask := OUT.OUT_049

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [headJab, prior, nearMatch, mask]⟩, active := some payer,
    turn := 3, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 6, resources := 10 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def start (s : GameState) (card : CardDef) : Option GameState := do
  let (s, held) ← placeInHand s payer card
  runActions s (act (.playCard held) :: passBoth)

private def reachDamage (s : GameState) : Option GameState :=
  runActions s (passBoth ++ [other .defendDone] ++ passBoth ++ passBoth)

private def choosesAddedName (s : GameState) (name : String) : Option GameState := do
  let .chooseModal player _ _ _ modes _ :: _ := s.pending | none
  let index ← modes.findIdx? fun
    | .grant _ (.addNames names) _ => names.contains name
    | .prim (.modifyCardsByName _ (some chosen)) => chosen == name
    | _ => false
  runActions s [⟨.player player, .pickMode index⟩]

private def water (card : CardDef) (accepts : Bool) : Option Bool := do
  let attacking ← start (board [card]) card
  let hit ← reachDamage attacking
  let offered ← resolveSingleTrigger hit
  let paid ← runActions offered [act (.pickMay accepts)]
  let resolved ← if accepts then choosesAddedName paid headJab.front.name else some paid
  let link ← resolved.combat.bind CombatChain.activeLink?
  let attack ← link.attack
  let names := resolved.linkAttackNames link
  let lki := captureLki resolved attack payer
  return card.front.wfBool && names.contains card.front.name &&
    names.contains headJab.front.name == accepts &&
    lki.names.contains headJab.front.name == accepts &&
    (resolved.poolOf payer).resources == (offered.poolOf payer).resources - (if accepts then 1 else 0)

#guard [OUT.OUT_068_R, OUT.OUT_069_Y, OUT.OUT_070_B].all fun card =>
  water card true == some true && water card false == some true

private def usesPriorNames (card : CardDef) (printed : CardDef) (retrace : Bool) : Option Bool := do
  let first ← start (board [card]) printed
  let hit ← reachDamage first
  let continuing ← runActions hit passBoth
  let second ← start continuing card
  let enabled := !retrace || printed.id == prior.id
  let resolved ← if enabled then do
    let choosing ← resolveSingleTrigger second
    choosesAddedName choosing (if retrace then headJab.front.name else printed.front.name)
  else some second
  let link ← resolved.combat.bind CombatChain.activeLink?
  let names := resolved.linkAttackNames link
  let earned := if retrace then headJab.front.name else printed.front.name
  return card.front.wfBool && names.contains card.front.name && names.contains earned == enabled &&
    linkAttackPower resolved link == (card.front.power.getD 0).toNat + (if retrace && enabled then 2 else 0) &&
    linkHasKeyword resolved link .goAgain == (if retrace then enabled else true)

#guard [PEN.PEN_037_R, PEN.PEN_038_Y, PEN.PEN_039_B].all fun card => usesPriorNames card prior false == some true
#guard usesPriorNames HNT.HNT_249_B prior true == some true
#guard usesPriorNames HNT.HNT_249_B nearMatch true == some true

private def maskNamesNextPlay : Option Bool := do
  let (s, gear) ← placeCard (board []) payer .head mask
  let choosing ← runActions s (act (.activateAbility gear 0 none) :: passBoth)
  let ready ← choosesAddedName choosing headJab.front.name
  let first ← start ready prior
  let firstLink ← first.combat.bind CombatChain.activeLink?
  let hit ← reachDamage first
  let continuing ← runActions hit passBoth
  let second ← start continuing nearMatch
  let secondLink ← second.combat.bind CombatChain.activeLink?
  let older ← second.combat.bind CombatChain.prevLink?
  return mask.front.wfBool && ready.locate gear == none &&
    first.linkAttackNames firstLink == [prior.front.name, headJab.front.name] &&
    second.linkAttackNames older == [prior.front.name, headJab.front.name] &&
    second.linkAttackNames secondLink == [nearMatch.front.name] &&
    comboActive second [headJab.front.name]

#guard maskNamesNextPlay == some true

end FabTest.GainedCardNames
