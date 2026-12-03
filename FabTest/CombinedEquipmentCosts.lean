module

import FabCards.PEN
import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.CombinedEquipmentCosts

open Fab FabCards FabTest.CruSimulationFixtures

private def zombie : CardDef :=
  { id := ⟨"Fixture blue Zombie"⟩
    front := {
      name := "Fixture blue Zombie", types := [.action], subtypes := [.ally, .zombie],
      color := some .blue, life := some 2 } }

private def plain : CardDef :=
  { id := ⟨"Fixture red action"⟩
    front := { name := "Fixture red action", types := [.action], color := some .red } }

private def aura : CardDef :=
  { id := ⟨"Fixture aura counting as Runechant"⟩
    front := {
      name := "Fixture non-Runechant", types := [.action], subtypes := [.aura],
      abilities := [.static_ none .self_ .countsAsRunechant] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, zombie, plain, aura]⟩, active := some payer, turn := 6,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 40).setPool payer { resources := 8, actionPoints := 2 }

private def discardCost (s : GameState) (gear discard : ObjId) : Option (GameState × GameState) := do
  let selecting ← runActions s [act (.activateAbility gear 0)]
  let paid ← runActions selecting [act (.pickShuffleCard (some discard)), act (.pickShuffleCard none)]
  return (selecting, paid)

private def bandana : Option Bool := do
  let card := SEA.SEA_179
  let (s, gear) ← placeCard (board card) payer .head card
  let (s, paying) ← placeInHand s payer zombie
  let (s, top) ← placeCard s payer .deck plain
  let (_, paid) ← discardCost s gear paying
  let eligible ← (paid.zone (.player payer .graveyard)).find? fun id =>
    (paid.cardDefOf? id).any (·.id == zombie.id)
  let choosing ← runActions paid passBoth
  let done ← runActions choosing [act (.pickShuffleCard (some eligible)), act (.pickShuffleCard none)]
  let [first, last] := done.zone (.player payer .deck) | none
  return card.front.wfBool && first == top && (done.cardDefOf? last).any (·.id == zombie.id) &&
    (paid.locate gear).isNone && (done.poolOf payer).actionPoints == 2

#guard bandana == some true

private def discardAndDestroy (card : CardDef) (arms : Bool) : Option Bool := do
  let slot := if arms then ZoneKind.arms else .head
  let (s, gear) ← placeCard (board card) payer slot card
  let (s, wrong) ← placeInHand s payer plain
  let ability := act (.activateAbility gear 0)
  let unavailable := !(legalActions s).contains ability
  let (s, paying) ← placeInHand s payer zombie
  let (s, _) ← placeCard s payer .deck plain
  let (selecting, paid) ← discardCost s gear paying
  let done ← runActions paid passBoth
  let reward := if arms then (applyDamageWithPrevention done payer .physical 3).1.lifeOf payer == 19
    else (done.zone (.player payer .hand)).length == 2
  return card.front.wfBool && unavailable && (legalActions s).contains ability &&
    !(legalActions selecting).contains (act (.pickShuffleCard (some wrong))) &&
    (paid.locate gear).isNone && (paid.locate paying).isNone && reward

#guard discardAndDestroy PEN.PEN_152 false == some true
#guard discardAndDestroy IAR.IAR_056 true == some true

private def permanentCost (card : CardDef) (robe : Bool) : Option Bool := do
  let (s, gear) ← placeCard (board card) payer .chest card
  let (s, ours) ← placeCard s payer .permanent aura
  let (s, theirs) ← placeCard s opponent .permanent aura
  let choosing ← runActions s [act (.activateAbility gear 0)]
  let paid ← runActions choosing [act (.pickObjectTarget ours)]
  let done ← runActions paid passBoth
  let result := if robe then
    let physical := (applyDamageWithPrevention done payer .physical 2).1
    let arcane := (applyDamageWithPrevention physical payer .arcane 2).1
    physical.lifeOf payer == 18 && arcane.lifeOf payer == 17
    else (done.poolOf payer).resources == (s.poolOf payer).resources + 1 &&
      (done.poolOf payer).actionPoints == (s.poolOf payer).actionPoints
  return card.front.wfBool && !(legalActions choosing).contains (act (.pickObjectTarget theirs)) &&
    (paid.locate gear).isNone && (paid.locate ours).isNone && (done.locate theirs).isSome && result

#guard permanentCost ROS.ROS_115 false == some true
#guard permanentCost PEN.PEN_094 true == some true

private def reach : Option Bool := do
  let card := PEN.PEN_154
  let (s, gear) ← placeCard (board card) payer .arms card
  let (s, corpse) ← placeCard s payer .graveyard zombie
  let (s, discard) ← placeInHand s payer plain
  let choosing ← runActions s (act (.activateAbility gear 0) :: passBoth)
  let returning ← runActions choosing [act (.pickShuffleCard (some corpse)), act (.pickShuffleCard none)]
  let done ← runActions returning [act (.pickDiscardCard discard)]
  return card.front.wfBool && (done.locate gear).isNone &&
    (done.zone (.player payer .hand)).any (fun id => (done.cardDefOf? id).any (·.id == zombie.id)) &&
    (done.zone (.player payer .graveyard)).any (fun id => (done.cardDefOf? id).any (·.id == plain.id))

#guard reach == some true

end FabTest.CombinedEquipmentCosts
