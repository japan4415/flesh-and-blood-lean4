module

import FabCards.EVR
import FabCards.MPG
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.MPG
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.AttackKeywordDenial

open Fab FabCards FabTest.CruSimulationFixtures

private def actuate (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def striking (name : String) (subclass : Supertype) (keyword : KeywordInst) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, subtypes := [.attack], types := [.action], cost := some { actionPoints := 1 }
      supertypes := [subclass], power := some 6, keywords := [keyword, .goAgain] } }

private def powerful := striking "Fixture Dominate attack" .generic .dominate
private def mirageAttack := striking "Fixture Illusionist attack" (.class_ .illusionist) .phantasm
private def another := striking "Fixture non-Illusionist attack" .generic .phantasm

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, turn := 5, phase := .actionPhase,
    active := some payer, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 5, resources := 9 }

private def passPair (state : GameState) : Option GameState := do
  let first ← (legalActions state).find? (·.kind == .pass)
  let passed ← runActions state [first]
  let second ← (legalActions passed).find? (·.kind == .pass)
  runActions passed [second]

private def deny (equipment queued : Bool) : Option Bool := do
  let response := if equipment then PEN.PEN_318 else MPG.MPG_128_B
  let s := board [response, powerful]
  let (s, source) ← placeCard s opponent (if equipment then .legs else .hand) response
  let (s, held) ← placeInHand s payer powerful
  let announced ← runActions s [actuate (.playCard held)]
  let starting ← if queued then some announced else passPair announced
  let linkedOrQueued := if queued then starting.zone .stack else starting.zone .combatChain
  let [target] := linkedOrQueued | none
  let ready ← runActions starting [actuate .pass]
  let spend := defend (.activateAbility source 0 (some target))
  let stacked ← runActions ready [spend]
  let applied ← passPair stacked
  let attacking ← if queued then passPair applied else some applied
  let link ← attacking.combat.bind CombatChain.activeLink?
  let id ← link.attack
  let withGrant := applyChainLinkMod attacking payer id [] (.paidAttack id) (.grantKeyword .dominate) .thisChainLink
  return (legalActions ready).contains spend && attacking.locate source == none &&
    (attacking.attackObjectKeywordDenials id).contains .dominate &&
    !linkHasKeyword withGrant ((withGrant.combat.bind CombatChain.activeLink?).getD link) .dominate &&
    (withGrant.characteristics id).all (fun chars => !chars.keywords.contains .dominate) &&
    linkAttackPower attacking link == (if equipment then 6 else 5)

#guard [true, false].all fun equipment =>
  [true, false].all fun queued => deny equipment queued == some true

private def playAttack (s : GameState) (card : CardDef) : Option GameState := do
  let (s, held) ← placeInHand s payer card
  runActions s (actuate (.playCard held) :: passBoth)

private def finishAttack (s : GameState) : Option GameState := do
  let defending ← passPair s
  let fought ← runActions defending (defend .defendDone :: passBoth ++ passBoth)
  passPair fought

private def passing (firstIllusionist : Bool) : Option Bool := do
  let card := EVR.EVR_142_B
  let (s, aura) ← placeCard (board [card, mirageAttack, another]) payer .permanent card
  let first ← playAttack s (if firstIllusionist then mirageAttack else another)
  let firstLink ← first.combat.bind CombatChain.activeLink?
  let closed ← finishAttack first
  let second ← playAttack closed mirageAttack
  let secondLink ← second.combat.bind CombatChain.activeLink?
  let (without, _) := destroyManyObjs second [aura]
  return linkHasKeyword first firstLink .phantasm == !firstIllusionist &&
    linkHasKeyword second secondLink .phantasm == firstIllusionist &&
    linkHasKeyword without secondLink .phantasm &&
    closed.attackSupertypesThisTurn.contains (payer, .class_ .illusionist) == firstIllusionist

#guard [true, false].all fun firstIllusionist => passing firstIllusionist == some true

end FabTest.AttackKeywordDenial
