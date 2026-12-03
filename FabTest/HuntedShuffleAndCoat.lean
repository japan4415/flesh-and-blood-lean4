module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.HuntedShuffleAndCoat

open Fab FabCards FabTest.CruSimulationFixtures

private def spell (name : String) (draconic : Bool := false) (resources : Nat := 0) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.instant], cost := some { resources }, pitch := some 1
               supertypes := if draconic then [.talent .draconic] else [] } }

private def plain := spell "Coat neutral fixture"
private def dragon := spell "Coat Draconic fixture" true
private def needsPitch := spell "Schism pitch fixture" false 3

private def instantGear : CardDef :=
  { id := ⟨"Coat unaffected ability fixture"⟩
    front := { name := "Coat unaffected ability fixture", types := [.equipment], subtypes := [.head]
               abilities := [.activated .instant false {} [] none false { body := .nop }] } }

private def board : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[HNT.HNT_000_B, HNT.HNT_148, plain, dragon, needsPitch, instantGear]⟩,
    active := some payer, turn := 2, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((state.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def coat (fromArsenal : Bool) : Option Bool := do
  let equipment := HNT.HNT_148
  let (state, source) ← placeCard board payer .chest equipment
  let (state, gear) ← placeCard state payer .head instantGear
  let (state, allowed) ← placeCard state payer (if fromArsenal then .arsenal else .hand) dragon
  let (state, blocked) ← placeInHand state payer plain
  let paid ← runActions state [act (.activateAbility source 0)]
  let resolved ← runActions paid passBoth
  let pending := legalActions resolved
  let reset := resolved.finishTurnEffects
  return equipment.wfBool && (paid.locate source).isNone &&
    (resolved.poolOf payer).resources == 1 && (resolved.poolOf payer).actionPoints == 1 &&
    pending.contains (act (.playCard allowed)) && !pending.contains (act (.playCard blocked)) &&
    pending.contains (act (.activateAbility gear 0)) &&
    (legalActions reset).contains (act (.playCard blocked))

#guard [true, false].all fun fromArsenal => coat fromArsenal == some true

private def shuffled (pitcher : PlayerId) (full empty : Bool) : Option Bool := do
  let card := HNT.HNT_000_B
  let other := if pitcher == payer then opponent else payer
  let (state, cast) ← placeInHand board pitcher needsPitch
  let (state, gem) ← placeInHand state pitcher card
  let (state, top) ← placeCard state pitcher .deck plain
  let (state, bottom) ← placeCard state pitcher .deck dragon
  let (state, stock) ← if empty then some (state, []) else do
    let (state, first) ← placeCard state other .deck plain
    let (state, second) ← placeCard state other .deck dragon
    some (state, [first, second])
  let state ← if full then (placeCard state pitcher .arsenal plain).map Prod.fst else some state
  let initialArsenal := state.zone (.player pitcher .arsenal)
  let start ← if pitcher == payer then some state else runActions state [act .pass]
  let pitched ← runActions start [⟨.player pitcher, .playCard cast⟩, ⟨.player pitcher, .pitchCard gem⟩]
  let [trigger] := pitched.pendingTriggers | none
  let passes := if pitcher == payer then passBoth else passBoth.reverse
  let requested ← runActions pitched ([act (.pickTriggerStart pitcher),
    ⟨.player pitcher, .pickTrigger trigger.id⟩] ++ passes)
  let shuffledPitcher ← runActions requested [⟨.chance, .shuffleOrder [top, bottom]⟩]
  let shuffledBoth ← runActions shuffledPitcher [⟨.chance, .shuffleOrder stock⟩]
  let pitchZone := Zone.player pitcher .pitch
  let ownArsenal := Zone.player pitcher .arsenal
  let otherArsenal := Zone.player other .arsenal
  let ownLoaded := (shuffledBoth.zone ownArsenal).head?
  let otherLoaded := (shuffledBoth.zone otherArsenal).head?
  return card.wfBool && card.isLegendary &&
    (pitched.zone pitchZone).any (fun id => (pitched.cardDefOf? id).any (·.id == card.id)) &&
    requested.pending.head? == some (.chanceShuffle (.player pitcher .deck)) &&
    shuffledPitcher.pending.head? == some (.chanceShuffle (.player other .deck)) &&
    shuffledPitcher.zone ownArsenal == initialArsenal && (shuffledPitcher.zone otherArsenal).isEmpty &&
    (shuffledBoth.zone ownArsenal).length == 1 &&
    (if full then shuffledBoth.zone ownArsenal == initialArsenal else
      ownLoaded.any fun id => (shuffledBoth.obj? id).any (·.faceDown) &&
        (shuffledBoth.cardDefOf? id).any (·.id == plain.id)) &&
    (if empty then otherLoaded.isNone else
      otherLoaded.any fun id => (shuffledBoth.obj? id).any (·.faceDown) &&
        (shuffledBoth.cardDefOf? id).any (·.id == plain.id))

#guard [payer, opponent].all fun pitcher => [true, false].all fun full =>
  [true, false].all fun empty => shuffled pitcher full empty == some true

end FabTest.HuntedShuffleAndCoat
