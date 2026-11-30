module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Tales of Aria Earth equipment payments and prevention -/

namespace FabTest.EleEarthEquipmentSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 2, actionPoints := 1 }

private def crownPay (state : GameState) (crown card : ObjId) : Option GameState := do
  let origin := Zone.player payer .arsenal
  if state.locate card != some origin || !(state.obj? card).any (·.faceDown) then none else
    let (announced, events) ← applyFrame state ⟨.player payer, .activateAbility crown 0 none⟩
    let (moved, id) ← moveObj announced card (.player payer .deck) .bottom true
    let event := Event.moved card id origin (.player payer .deck)
    ((advance 64 moved (events ++ [event])).toOption).map Prod.fst

-- ELE115 uses a face-down arsenal card as part of the cost. An empty
-- deck returns that same physical card. The shield applies to damage, not life loss.
private def crownOfSeeds (empty arcane fresh : Bool) : Option Bool := do
  let shield : Effect := .prim (.preventNextDamage .controller (.const 1) .thisTurn none)
  let crown : CardDef :=
    { id := ⟨"simulation-hidden-arsenal-defense-equipment"⟩
      front := { name := "Test defensive head equipment", types := [.equipment], subtypes := [.head],
                 defense := some 0, supertypes := [.talent .earth],
                 abilities := [.activated .instant true { resources := 1 } [] none false
                   { body := .seqL [.prim (.draw .controller (.const 1)), shield] }] } }
  let marker (name : String) : CardDef := { id := ⟨name⟩, front := { name, types := [.action] } }
  let stored := marker "Test paid face-down card"
  let top := marker "Test initial deck card"
  let (equipped, source) ← placeCard (board [crown, stored, top]) payer .head crown
  let (withCard, id) ← placeCard equipped payer .arsenal stored
  let original ← withCard.obj? id >>= (·.kind.phys?)
  let hidden := updateSingleObject withCard id (fun obj => { obj with faceDown := true })
  let (ready, topId) ← if empty then some (hidden, none) else do
    let (filled, id) ← placeCard hidden payer .deck top
    some (filled, some id)
  let paid ← crownPay ready source id
  let resolved ← runActions paid passBoth
  let [drawn] ← some (resolved.zone (.player payer .hand)) | none
  let actual ← resolved.obj? drawn >>= (·.kind.phys?)
  let lifeLoss := (execPrim resolved payer source [] (.loseLife .controller (.const 1))).1
  let expired := { lifeLoss with activeReplacements := [], turn := lifeLoss.turn + 1 }
  let tracking := if fresh then lifeLoss else expired
  let kind := if arcane then DamageKind.arcane else .physical
  let (hurt, _) := applyDamageWithPrevention tracking payer kind 2
  let (again, _) := applyDamageWithPrevention hurt payer kind 1
  let (extra, second) ← placeCard resolved payer .arsenal stored
  let restored := updateSingleObject extra second (fun obj => { obj with faceDown := true })
  return (crownPay withCard source id).isNone && (crownPay equipped source id).isNone &&
    (paid.poolOf payer).resources == 1 && (resolved.poolOf payer).actionPoints == 1 &&
    paid.activatedThisTurn.contains (source, 0) && (crownPay restored source second).isNone &&
    lifeLoss.lifeOf payer == 29 && hurt.lifeOf payer == (if fresh then 28 else 27) &&
    again.lifeOf payer == (if fresh then 27 else 26) &&
    (if empty then actual == original else actual != original) &&
    (resolved.cardDefOf? drawn).any (·.id == if empty then stored.id else top.id) &&
    (resolved.zone (.player payer .deck)).length == (if topId.isSome then 1 else 0)

#guard [true, false].all fun empty => [true, false].all fun arcane =>
  [true, false].all fun fresh => crownOfSeeds empty arcane fresh == some true

-- ELE116 pays three resources and sacrifices its source. Verify both
-- eligible card types and recheck the target after a response changes zones.
private def plume (isInstant usePitch moves : Bool) : Option Bool := do
  let equipment : CardDef :=
    { id := ⟨"simulation-targeted-earth-recovery-equipment"⟩
      front := { name := "Test Earth graveyard recovery equipment", types := [.equipment], subtypes := [.head],
                 defense := some 0, supertypes := [.talent .earth],
                 abilities := [.activated .instant false { resources := 3 } [{ cost := .destroySelf }] none false
                   { body := .nop }] } }
  let card (name : String) (type : CardType) (talent : Talent) : CardDef :=
    { id := ⟨name⟩, front := { name, types := [type], supertypes := [.talent talent], pitch := some 3 } }
  let target := card "Test card to recover" (if isInstant then .instant else .action) .earth
  let rejected := card "Test talent mismatch" .action .elemental
  let offered := card "Test pitch payment for equipment" .action .ice
  let graveyard := Zone.player payer .graveyard
  let costPool := if usePitch then { actionPoints := 1 } else { resources := 3, actionPoints := 1 }
  let start := (board [equipment, target, rejected, offered]).setPool payer costPool
  let (equipped, source) ← placeCard start payer .head equipment
  let (withEligible, selected) ← placeCard equipped payer .graveyard target
  let (withMismatch, wrong) ← placeCard withEligible payer .graveyard rejected
  let (withOther, foe) ← placeCard withMismatch opponent .graveyard target
  let (ready, pitch) ← placeInHand withOther payer offered
  let eligible (state : GameState) (id : ObjId) :=
    state.locate id == some graveyard && (state.objectFace? id).any fun face =>
      face.supertypes.contains (.talent .earth) && (face.hasType .action || face.hasType .instant)
  let activate : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let paying ← runActions ready [activate]
  let announced ← if usePitch then runActions paying [⟨.player payer, .pitchCard pitch⟩] else some paying
  let layer ← (announced.zone .stack).head?
  let responding ← if moves then (moveObj announced selected (.player payer .banished) .top false).map Prod.fst
    else some announced
  let info ← responding.layerMeta.get? layer.n
  let retrieval := if eligible responding selected then Effect.prim (.moveCard (.declared selected) .hand .top false)
    else .nop
  let modified := { responding with layerMeta := responding.layerMeta.insert layer.n { info with triggerEffect := some retrieval } }
  let resolved ← runActions modified passBoth
  let hand := (resolved.zone (.player payer .hand)).filter fun id => (resolved.cardDefOf? id).any (·.id == target.id)
  return eligible ready selected && !eligible ready wrong && !eligible ready foe &&
    (if usePitch then paying.locate source == some (.player payer .head) else true) &&
    (announced.zone (.player payer .head)).isEmpty && (announced.poolOf payer).resources == 0 &&
    (announced.zone (.player payer .pitch)).length == (if usePitch then 1 else 0) &&
    resolved.locate wrong == some graveyard && resolved.locate foe == some (.player opponent .graveyard) &&
    hand.length == (if moves then 0 else 1) && (resolved.zone (.player payer .banished)).length == (if moves then 1 else 0)

#guard [true, false].all fun instant => [true, false].all fun pitch =>
  [true, false].all fun moved => plume instant pitch moved == some true

end FabTest.EleEarthEquipmentSimulations
