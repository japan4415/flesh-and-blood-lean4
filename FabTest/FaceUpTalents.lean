module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.FaceUpTalents

open Fab FabCards FabTest.CruSimulationFixtures

private def colors : CardDef := PEN.PEN_206_R
private def talents : List Talent := [.earth, .ice, .lightning]

private def board (cards : List CardDef := []) (resources : Nat := 0) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨colors :: cards⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources, actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def hasTalents (types : List Supertype) (publicFace : Bool) : Bool :=
  types.contains (.talent .elemental) &&
    talents.all (fun talent => types.contains (.talent talent) == publicFace)

private def visible (zone : ZoneKind) (faceDown publicFace : Bool) : Option Bool := do
  let (placed, id) ← placeCard (board []) payer zone colors
  let s := updateSingleObject placed id (fun object => { object with faceDown })
  let face ← s.objectFace? id
  let chars ← s.characteristics id
  let definition ← s.cardDefOf? id
  return hasTalents face.supertypes publicFace && hasTalents chars.supertypes publicFace &&
    hasTalents definition.front.supertypes publicFace

#guard colors.wfBool && [ZoneKind.hand, .deck, .inventory, .outside].all (fun zone =>
  visible zone false false == some true && visible zone true false == some true)

#guard [ZoneKind.arsenal, .banished, .pitch, .graveyard, .soul, .subcards, .permanent].all fun zone =>
  visible zone false true == some true && visible zone true false == some true

private def strike : Option Bool := do
  let card := PEN.PEN_205_R
  let (s, attack) ← placeInHand (board [card]) payer card
  let (s, aria) ← placeInHand s payer colors
  let onChain ← runActions s
    ([act (.playCard attack), act (.pickHandCostCard aria)] ++ passBoth ++ passBoth)
  let link ← onChain.combat.bind CombatChain.activeLink?
  let [banished] := onChain.zone (.player payer .banished) | none
  return linkAttackPower onChain link == 7 && linkHasKeyword onChain link .dominate &&
    linkHasKeyword onChain link .goAgain &&
    (onChain.objectFace? banished).any (fun face => hasTalents face.supertypes true)

#guard strike == some true

private def pitchBondAndFusion : Option Bool := do
  let veil := PEN.PEN_204_R
  let (s, reaction) ← placeInHand (board [veil]) payer veil
  let (s, aria) ← placeInHand s payer colors
  let privateFusion := talents.all fun talent =>
    (fusionMaterials s payer { talents := [talent], requiresAll := true }).isEmpty
  let done ← runActions s ([act (.playCard reaction), act (.pitchCard aria)] ++ passBoth)
  let [pitched] := done.zone (.player payer .pitch) | none
  return privateFusion && done.lifeOf opponent == 39 &&
    (done.objectFace? pitched).any (fun face => hasTalents face.supertypes true) &&
    talents.all (fun talent => done.pitchedMatchingThisTurn payer { supertypes := [.talent talent] })

#guard pitchBondAndFusion == some true

private def ordinaryReveal : Option Bool := do
  let (s, id) ← placeCard (board []) payer .deck colors
  let s := updateSingleObject s id (fun object => { object with faceDown := true })
  let reveal := Effect.bindRevealTopCount .controller 1
    { supertypes := talents.map Supertype.talent } ⟨0⟩
    (.prim (.gainLife .controller (.varVal ⟨0⟩)))
  let pending := Frame.run payer id false [] [reveal] :: s.pending
  let (done, events) ← (advance 64 { s with pending } []).toOption
  return events.contains (.revealed payer id colors.id) && done.lifeOf payer == 41 &&
    (done.objectFace? id).any (fun face => hasTalents face.supertypes false)

#guard ordinaryReveal == some true

private def lexiFlip : Option Bool := do
  let hero := ELE.ELE_031
  let opposing : CardDef :=
    { id := ⟨"Colors of Aria Lexi opponent"⟩
      front := { name := "Colors of Aria Lexi opponent", types := [.hero] } }
  let frost := ELE.ELE_111
  let (s, lexi) ← placeCard (board [hero, opposing, frost] 3) payer .hero hero
  let (s, other) ← placeCard s opponent .hero opposing
  let (s, aria) ← placeCard s payer .arsenal colors
  let s := updateSingleObject s aria (fun object => { object with faceDown := true })
  let ready ← runActions s (act (.activateAbility lexi 0 (some aria) (some other)) :: passBoth)
  let stack ← runActions ready [act (.playCard aria)]
  let [layer] := stack.zone .stack | none
  let attack ← runActions stack (passBoth ++ passBoth)
  let link ← attack.combat.bind CombatChain.activeLink?
  return controlledPermanentCount ready opponent frost.id == 1 &&
    (stack.characteristics layer).any (fun chars => hasTalents chars.supertypes true) &&
    talents.all (fun talent => attack.linkHasSupertype link (.talent talent)) &&
    linkHasKeyword attack link .goAgain

#guard lexiFlip == some true

end FabTest.FaceUpTalents
