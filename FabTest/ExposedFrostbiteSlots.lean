module

import FabCards.IAR
import FabCards.MPG
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabCards.MPG
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.ExposedFrostbiteSlots

open Fab FabCards FabTest.CruSimulationFixtures

private def armor : CardDef := {
  id := ⟨"Exposure armor fixture"⟩
  front := { name := "Exposure armor", types := [.equipment], defense := some 1 } }

private def spell (ice : Bool) : CardDef := {
  id := ⟨if ice then "Exposure ice fixture" else "Exposure ordinary fixture"⟩
  front := {
    name := "Exposure fixture", types := [.instant], color := some .blue, pitch := some 3
    cost := some {}, supertypes := if ice then [.talent .ice] else [] } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[armor, spell true, spell false, ELE.ELE_109, ELE.ELE_111] ++ cards⟩
    active := some payer, turn := 4, phase := .actionPhase
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def isPlacement (player : PlayerId) (slot : EquipSlot) : Effect → Bool
  | .prim (.equipmentOperation (.createFrostbiteAt _ (some (owner, chosen)))) =>
    owner == player && chosen == slot
  | _ => false

private def frostIn (s : GameState) (player : PlayerId) (slot : EquipSlot) : Bool :=
  (s.zone (equipSlotZone player slot)).any fun id =>
    (s.cardDefOf? id).any (·.id == ELE.ELE_111.id) &&
      (s.obj? id).any (fun token => token.owner == payer && token.controller == player)

private def spike : Option Bool := do
  let card := PEN.PEN_226_B
  let (s, source) ← placeInHand (board [card]) payer card
  let (s, _) ← placeCard s payer .arms armor
  let (s, armorId) ← placeCard s opponent .head armor
  let (s, defender) ← moveObj s armorId .combatChain
  let link : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent, defending := [defender]
    attackLki := { cardId := none, name := "", owner := payer, controller := payer }
    defendingEquipmentOrigins := [(defender, .player opponent .head)] }
  let s := { s with combat := some { step := .reaction, links := [link] } }
  let offered ← runActions s (act (.playCard source) :: passBoth)
  let some (.chooseModal _ _ _ _ options _) := offered.pending.head? | none
  let chosen ← options.findIdx? (isPlacement opponent .chest)
  let done ← runActions offered [act (.pickMode chosen)]
  return card.wfBool && !(options.any (isPlacement opponent .head)) &&
    !(options.any (isPlacement payer .arms)) && options.any (isPlacement payer .chest) &&
    frostIn done opponent .chest && paymentResourceSurcharge done opponent == 1 &&
    paymentResourceSurcharge done payer == 0

#guard spike == some true

private def jarl (ice : Bool) : Option Bool := do
  let (s, _) ← placeCard (board [MPG.MPG_000]) payer .hero MPG.MPG_000
  let (s, source) ← placeInHand s payer (spell ice)
  let played ← runActions s [act (.playCard source)]
  if !ice then return played.pendingTriggers.isEmpty
  let offered ← resolveSingleTrigger played
  let some (.chooseModal _ _ _ _ options _) := offered.pending.head? | none
  let selected ← options.findIdx? (isPlacement opponent .arms)
  let done ← runActions offered [act (.pickMode selected)]
  return MPG.MPG_000.wfBool && options.length == 4 && !(options.any (isPlacement payer .arms)) &&
    frostIn done opponent .arms

#guard [false, true].all fun ice => jarl ice == some true

private def oak (ice : Bool) : Option Bool := do
  let card := IAR.IAR_260_B
  let (s, source) ← placeInHand (board [card]) payer card
  let (s, resource) ← placeInHand s payer (spell ice)
  let (s, occupied) ← placeCard s opponent .head armor
  let declared ← runActions s [act (.playCard source), act (.pitchCard resource)]
  let attacking ← runActions declared (passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let hit ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let stacked ← runActions hit (act (.pickTriggerStart payer) ::
    hit.pendingTriggers.map (fun trigger => act (.pickTrigger trigger.id)))
  let done ← runActions stacked (if ice then passBoth ++ passBoth else passBoth)
  let earth := (done.zone (.player payer .permanent)).any fun id =>
    (done.cardDefOf? id).any (·.id == ELE.ELE_109.id)
  return card.wfBool && linkHasKeyword attacking link .dominate == ice && earth &&
    (hit.pendingTriggers.length == if ice then 2 else 1) &&
    !(frostIn done opponent .head) && done.locate occupied == some (.player opponent .head) &&
    frostIn done opponent .chest == ice && frostIn done opponent .arms == ice &&
    frostIn done opponent .legs == ice

#guard [false, true].all fun ice => oak ice == some true

end FabTest.ExposedFrostbiteSlots
