module

import FabCards.CRU
import FabCards.OUT
import FabTest.CruSimulationFixtures
import Fab.Invariant.Info
meta import FabCards.CRU
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures
meta import Fab.Invariant.Info

namespace FabTest.DiseaseSimulations

open Fab FabTest.CruSimulationFixtures

private def sandbox (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4
      turnOrder := [payer, opponent], phase := .actionPhase
      pending := [.priority payer 0, .endPhaseStart payer] }
  (start.setLife payer 20).setLife opponent 20

private def enterEndPhase (s : GameState) : Option GameState :=
  runActions s passBoth

private def orderEndTrigger (s : GameState) : Option GameState := do
  let started ← enterEndPhase s
  let [trigger] ← some started.pendingTriggers | none
  runActions started [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩]

private def fixture (name : String) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], pitch := some 3 } }

private def inertiaOrder : Option Bool := do
  let disease := FabCards.OUT.OUT_236
  let upper := fixture "deck-top"
  let arsenal := fixture "arsenal"
  let first := fixture "first-hand"
  let second := fixture "second-hand"
  let (withDisease, token) ← placeCard (sandbox [disease, upper, arsenal, first, second]) payer .permanent disease
  let (withDeck, top) ← placeCard withDisease payer .deck upper
  let (withArsenal, hidden) ← placeCard withDeck payer .arsenal arsenal
  let setFaceDown := updateSingleObject withArsenal hidden (fun obj => { obj with faceDown := true })
  let (withFirst, one) ← placeInHand setFaceDown payer first
  let (ready, two) ← placeInHand withFirst payer second
  let waiting ← orderEndTrigger ready
  let choose (id : ObjId) : Action := ⟨.player payer, .pickShuffleCard (some id)⟩
  let done : Action := ⟨.player payer, .pickShuffleCard none⟩
  let picked ← runActions waiting [choose two, choose hidden, choose one]
  let (completed, _) ← applyFrame picked done
  let deck := completed.zone (.player payer .deck)
  return (waiting.obj? token).isNone && !(legalActions waiting).contains done &&
    (view opponent waiting).selectionChoices.isEmpty && (view payer waiting).selectionChoices.length == 3 &&
    (legalActions picked).contains done && deck.head? == some top &&
    deck.filterMap (fun id => (completed.cardDefOf? id).map (·.id)) == [upper.id, second.id, arsenal.id, first.id] &&
    (completed.zone (.player payer .hand)).isEmpty && (completed.zone (.player payer .arsenal)).isEmpty

#guard inertiaOrder == some true

private def frailtyPower (zone : ZoneKind) (afflictedOwner : PlayerId) : Option Nat := do
  let disease := FabCards.OUT.OUT_235
  let card := if zone == .weapon then FabCards.WTR.WTR_078 else FabCards.CRU.CRU_192_R
  let withEnergy := (sandbox [disease, card]).setPool payer { resources := 4, actionPoints := 1 }
  let (afflicted, _) ← placeCard withEnergy afflictedOwner .permanent disease
  let (twice, _) ← placeCard afflicted afflictedOwner .permanent disease
  let (ready, id) ← placeCard twice payer zone card
  let action := if zone == .weapon then ActionKind.attackWeapon id else .playCard id
  let attacked ← runActions ready (⟨.player payer, action⟩ :: passBoth)
  let link ← attacked.combat.bind CombatChain.activeLink?
  return linkAttackPower attacked link

#guard frailtyPower .hand payer == some 6
#guard frailtyPower .arsenal payer == some 4
#guard frailtyPower .arsenal opponent == some 6
#guard frailtyPower .weapon payer == some 0
#guard frailtyPower .weapon opponent == some 1

private def frailtyEnd : Option Bool := do
  let disease := FabCards.OUT.OUT_235
  let (ours, own) ← placeCard (sandbox [disease]) payer .permanent disease
  let (ready, theirs) ← placeCard ours opponent .permanent disease
  let completed ← orderEndTrigger ready
  return (completed.obj? own).isNone && (completed.obj? theirs).isSome

#guard frailtyEnd == some true

end FabTest.DiseaseSimulations
