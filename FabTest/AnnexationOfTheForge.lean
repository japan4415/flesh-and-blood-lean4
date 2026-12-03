module

import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.AnnexationOfTheForge

open Fab FabCards FabTest.CruSimulationFixtures
open FabCards.MPG

private def helmet : CardDef := {
  id := ⟨"Annexation head fixture"⟩
  front := {
    name := "Annexation head fixture", types := [.equipment], subtypes := [.head], defense := some 1
    abilities := [.triggered .onEquipped false none none {
      body := .prim (.createToken .controller WTR.WTR_075.id 1) }] } }

private def guardian : CardDef := {
  id := ⟨"Annexation guardian fixture"⟩
  front := {
    name := "Annexation guardian fixture", types := [.hero], supertypes := [.class_ .guardian]
    life := some 30 } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[MPG_031_Y, helmet, guardian, WTR.WTR_075]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent]
    phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 5 }

private def scenario (defend occupied : Bool) : Option Bool := do
  let (s, _) ← placeCard board opponent .hero guardian
  let (s, cast) ← placeInHand s payer MPG_031_Y
  let (s, equip) ← placeCard s opponent .head helmet
  let s := updateSingleObject s equip (fun card => { card.addCounterVal .plusOneDefense 1 with tapped := true })
  let (s, own) ← if occupied then placeCard s payer .head helmet else some (s, ⟨100⟩)
  let ready ← runActions s (⟨.player payer, .playCard cast⟩ :: passBoth ++ passBoth)
  let declared := if defend then [⟨.player opponent, .defendCard equip⟩] else []
  let hit ← runActions ready (declared ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let link ← hit.combat.bind CombatChain.activeLink?
  let target ← if defend then link.defending.head? else some equip
  let settled ← resolveSingleTrigger hit
  let chosen := if occupied then opponent else payer
  let slot := Zone.player chosen .head
  let located := if defend then Zone.combatChain else slot
  let found ← settled.obj? target
  let settledLink ← settled.combat.bind CombatChain.activeLink?
  let triggered := settled.pendingTriggers
  let done ← if occupied then some settled else resolveSingleTrigger settled
  let surge := done.visibleControlledPermanentCount payer { types := [.token], nameIn := ["Seismic Surge"] }
  return MPG_031_Y.wfBool && found.owner == opponent && found.controller == chosen &&
    found.tapped && found.counterCount .plusOneDefense == 1 && settled.locate target == some located &&
    (!defend || (settledLink.defending.contains target &&
      settledLink.defendingEquipmentOrigins.contains (target, slot))) &&
    (!occupied || settled.locate own == some (.player payer .head)) &&
    triggered.length == (if occupied then 0 else 1) && surge == (if occupied then 0 else 1)

#guard [false, true].all fun defending =>
  [false, true].all fun occupied => scenario defending occupied == some true

end FabTest.AnnexationOfTheForge
