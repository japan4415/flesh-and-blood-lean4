module

import FabTest.CruSimulationFixtures
import FabCards.ThroughEle
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughEle

/-! # Tales of Aria Earth equipment payments and prevention -/

namespace FabTest.EleEarthEquipmentSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 2, actionPoints := 1 }

-- ELE115 uses a face-down arsenal card as part of the cost. An empty
-- deck returns that same physical card. The shield applies to damage, not life loss.
private def crownOfSeeds (empty arcane fresh usePitch : Bool) : Option Bool := do
  let crown ← FabCards.throughEleDB.find? ⟨"ELE_115"⟩
  let marker (name : String) : CardDef := { id := ⟨name⟩, front := { name, types := [.action] } }
  let stored := marker "Test paid face-down card"
  let top := marker "Test initial deck card"
  let pitchCard := marker "Test pitched card"
  let red := { pitchCard with front := { pitchCard.front with pitch := some 1 } }
  let initial := (board [crown, stored, top, red]).setPool payer
    { resources := if usePitch then 0 else 2, actionPoints := 1 }
  let (withPitch, pitch) ← placeInHand initial payer red
  let (equipped, source) ← placeCard withPitch payer .head crown
  let (withCard, id) ← placeCard equipped payer .arsenal stored
  let original ← withCard.obj? id >>= (·.kind.phys?)
  let hidden := updateSingleObject withCard id (fun obj => { obj with faceDown := true })
  let (ready, topId) ← if empty then some (hidden, none) else do
    let (filled, id) ← placeCard hidden payer .deck top
    some (filled, some id)
  let use (card : Option ObjId) : Action := ⟨.player payer, .activateAbility source 0 card⟩
  let started ← runActions ready [use (some id)]
  let (paid, rolledBack) ← if usePitch then do
    let cancelled ← runActions started [⟨.player payer, .cancelPlay⟩]
    let paid ← runActions started [⟨.player payer, .pitchCard pitch⟩]
    some (paid, cancelled.locate id == some (.player payer .arsenal) &&
      (cancelled.obj? id).any (·.faceDown) && (cancelled.zone .stack).isEmpty)
    else some (started, true)
  let resolved ← runActions paid passBoth
  let [drawn] ← some ((resolved.zone (.player payer .hand)).filter (· != pitch)) | none
  let actual ← resolved.obj? drawn >>= (·.kind.phys?)
  let lifeLoss := (execPrim resolved payer source [] (.loseLife .controller (.const 1))).1
  let (expired, _) ← (advance 64 { lifeLoss with pending := [.endTurnCleanup payer] } []).toOption
  let tracking := if fresh then lifeLoss else expired
  let kind := if arcane then DamageKind.arcane else .physical
  let (hurt, _) := applyDamageWithPrevention tracking payer kind 2
  let (again, _) := applyDamageWithPrevention hurt payer kind 1
  let (extra, second) ← placeCard resolved payer .arsenal stored
  let restored := updateSingleObject extra second (fun obj => { obj with faceDown := true })
  return !(legalActions withCard).contains (use (some id)) &&
    !(legalActions equipped).contains (use none) && rolledBack &&
    (paid.zone (.player payer .arsenal)).isEmpty &&
    (paid.poolOf payer).resources == (if usePitch then 0 else 1) && (resolved.poolOf payer).actionPoints == 1 &&
    paid.activatedThisTurn.contains (source, 0) && !(legalActions restored).contains (use (some second)) &&
    lifeLoss.lifeOf payer == 29 && hurt.lifeOf payer == (if fresh then 28 else 27) &&
    again.lifeOf payer == (if fresh then 27 else 26) &&
    (if empty then actual == original else actual != original) &&
    (resolved.cardDefOf? drawn).any (·.id == if empty then stored.id else top.id) &&
    (resolved.zone (.player payer .deck)).length == (if topId.isSome then 1 else 0)

#guard [true, false].all fun empty => [true, false].all fun arcane =>
  [true, false].all fun fresh => [true, false].all fun usePitch => crownOfSeeds empty arcane fresh usePitch == some true

-- ELE116 pays three resources and sacrifices its source. Verify both
-- eligible card types and recheck the target after a response changes zones.
private def plume (isInstant usePitch moves : Bool) : Option Bool := do
  let equipment ← FabCards.throughEleDB.find? ⟨"ELE_116"⟩
  let card (name : String) (type : CardType) (talent : Talent) : CardDef :=
    { id := ⟨name⟩, front := { name, types := [type], supertypes := [.talent talent], pitch := some 3 } }
  let target := card "Test card to recover" (if isInstant then .instant else .action) .earth
  let rejected := card "Test talent mismatch" .action .elemental
  let wrongType := card "Test Earth card with an ineligible card type" .defenseReaction .earth
  let offered := card "Test pitch payment for equipment" .action .ice
  let graveyard := Zone.player payer .graveyard
  let costPool := if usePitch then { actionPoints := 1 } else { resources := 3, actionPoints := 1 }
  let start := (board [equipment, target, rejected, wrongType, offered]).setPool payer costPool
  let (equipped, source) ← placeCard start payer .head equipment
  let (withEligible, selected) ← placeCard equipped payer .graveyard target
  let (withMismatch, wrong) ← placeCard withEligible payer .graveyard rejected
  let (withWrongType, reaction) ← placeCard withMismatch payer .graveyard wrongType
  let (withHidden, hidden) ← placeCard withWrongType payer .graveyard target
  let publicTargets := updateSingleObject withHidden hidden (fun object => { object with faceDown := true })
  let (withOther, foe) ← placeCard publicTargets opponent .graveyard target
  let (ready, pitch) ← placeInHand withOther payer offered
  let activate (id : Option ObjId) : Action := ⟨.player payer, .activateAbility source 0 id⟩
  let (paying, events) ← (step 64 ready (activate (some selected))).toOption
  let announced ← if usePitch then runActions paying [⟨.player payer, .pitchCard pitch⟩] else some paying
  let layer ← (announced.zone .stack).head?
  let responding ← if moves then (moveObj announced selected (.player payer .banished) .top false).map Prod.fst
    else some announced
  let resolved ← runActions responding passBoth
  let hand := (resolved.zone (.player payer .hand)).filter fun id => (resolved.cardDefOf? id).any (·.id == target.id)
  let legal := legalActions ready
  return legal.contains (activate (some selected)) && events.contains (.targetedGraveyardCard layer selected) &&
    [none, some wrong, some reaction, some hidden, some foe].all (fun id => !legal.contains (activate id)) &&
    (if usePitch then paying.locate source == some (.player payer .head) else true) &&
    (announced.zone (.player payer .head)).isEmpty && (announced.poolOf payer).resources == 0 &&
    (announced.zone (.player payer .pitch)).length == (if usePitch then 1 else 0) &&
    resolved.locate wrong == some graveyard && resolved.locate foe == some (.player opponent .graveyard) &&
    hand.length == (if moves then 0 else 1) && (resolved.zone (.player payer .banished)).length == (if moves then 1 else 0)

#guard [true, false].all fun instant => [true, false].all fun pitch =>
  [true, false].all fun moved => plume instant pitch moved == some true

end FabTest.EleEarthEquipmentSimulations
