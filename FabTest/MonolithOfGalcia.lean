module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.MonolithOfGalcia

open Fab FabCards FabTest.CruSimulationFixtures

private def monolith := PEN.PEN_225_B

private def permanent (name : String) (kind : CardType) (subtype : Subtype) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [kind], subtypes := [subtype] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (thawAura : Bool) : Option Bool := do
  let ally := permanent "Monolith test ally" .action .ally
  let aura := permanent "Monolith test aura" .action .aura
  let item := permanent "Monolith test item" .action .item
  let boots := permanent "Monolith test boots" .equipment .legs
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[monolith, ally, aura, item, boots]⟩,
    active := some payer, turn := 3, phase := .actionPhase,
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((initial.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 3 }
  let (s, allyId) ← placeCard s opponent .permanent ally
  let (s, auraId) ← placeCard s opponent .permanent aura
  let (s, itemId) ← placeCard s payer .permanent item
  let (s, bootsId) ← placeCard s opponent .legs boots
  let (s, thawedItem) ← placeCard s opponent .permanent item
  let (s, hand) ← placeInHand s payer monolith
  let s := [allyId, auraId, bootsId, itemId].foldl (fun state id =>
    (execPrim state payer hand [] (.freezeChosenObject id)).1) s
  let modes ← monolith.front.playEffect.map EffectDef.modes
  let mode ← modes.findIdx? (·.targets.length == 4)
  let choosing ← runActions s [act (.playCard hand), act (.pickMode mode)]
  let selectingItem ← runActions choosing
    ([allyId, auraId, bootsId].map fun id => act (.pickObjectTarget id))
  let stacked ← runActions selectingItem [act (.pickObjectTarget itemId)]
  let stillFrozen := stacked.activeEffects.filter fun effect =>
    effect.target != .obj auraId || effect.op != .freeze
  let response := if thawAura then { stacked with activeEffects := stillFrozen } else stacked
  let passing ← runActions response [act .pass]
  let (settled, events) ← (step 64 passing ⟨.player opponent, .pass⟩).toOption
  let destroyed := events.filterMap fun | .destroyed id => some id | _ => none
  return monolith.wfBool && modes.length == 15 && destroyed ==
      (if thawAura then [allyId, bootsId, itemId] else [allyId, auraId, bootsId, itemId]) &&
    (settled.locate auraId).isSome == thawAura &&
    (settled.locate thawedItem).isSome &&
    !(legalActions selectingItem).contains (act (.pickObjectTarget thawedItem))

#guard scenario false == some true
#guard scenario true == some true

end FabTest.MonolithOfGalcia
