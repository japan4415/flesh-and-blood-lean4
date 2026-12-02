module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.DynastyHeroSurgeSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.DYN

private def filler : CardDef :=
  { id := ⟨"Test aura for Dynasty hero Surge"⟩
    front := { name := "Test aura for Dynasty hero Surge", types := [.action], subtypes := [.aura] } }

private def board (spell : CardDef) (amp : Bool) : GameState :=
  let amplification : ReplacementEffect :=
    { id := 0, source := ⟨900⟩, controller := payer, stage := .standard,
      action := .ampDamage 1, optional := false }
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[spell, filler]⟩, active := some payer, turn := 4,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0],
      activeReplacements := if amp then [amplification] else [] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 2, resources := 5 }

private def cast (s : GameState) (id : ObjId) : Option GameState :=
  runActions s ([⟨.player payer, .playCard id⟩, ⟨.player payer, .pickHeroTarget opponent⟩] ++ passBoth)

private def mindWarp (cards : Nat) (amp : Bool) : Option Bool := do
  let (s, spell) ← placeInHand (board DYN_194_Y amp) payer DYN_194_Y
  let (s, arsenal) ← placeCard s opponent .arsenal filler
  let (s, _) ← placeCard s opponent .deck filler
  let ready ← (List.range cards).foldlM (fun s _ => (placeInHand s opponent filler).map Prod.fst) s
  let pending ← cast ready spell
  let deck := Zone.player opponent .deck
  let shuffled ← if amp then do
      let .chanceShuffle target :: _ := pending.pending | none
      if target == deck then runActions pending [⟨.chance, .shuffleOrder (pending.zone deck).reverse⟩] else none
    else some pending
  return shuffled.lifeOf opponent == (if amp then 37 else 38) &&
    (shuffled.zone (.player opponent .hand)).length == (if amp then cards - 1 else cards) &&
    shuffled.zone (.player opponent .arsenal) == [arsenal]

#guard [0, 1, 3].all fun cards => [false, true].all fun amp => mindWarp cards amp == some true

private def sap (spell : CardDef) (amount : Nat) (amp accept : Bool) : Option Bool := do
  let (s, id) ← placeInHand (board spell amp) payer spell
  let (s, own) ← placeCard s payer .permanent filler
  let (s, target) ← placeCard s opponent .permanent filler
  let (s, other) ← placeCard s opponent .permanent filler
  let ready := updateSingleObject (updateSingleObject s own (·.addCounterVal .energy 1))
    target (·.addCounterVal .energy 2)
  let pending ← cast ready id
  let resolved ← if amp then do
      let .chooseModal who _ _ _ choices _ :: _ := pending.pending | none
      if who == payer && choices == [.prim (.removeCounter (.declared target) .energy (.const 1)), .nop] then
        runActions pending [⟨.player payer, .pickMode (if accept then 0 else 1)⟩]
      else none
    else some pending
  let counters (id : ObjId) := ((resolved.obj? id).map (·.counterCount .energy)).getD 0
  return resolved.lifeOf opponent == 40 - Int.ofNat (amount + if amp then 1 else 0) &&
    counters own == 1 && counters other == 0 && counters target == (if amp && accept then 1 else 2)

#guard [(DYN_206_R, 3), (DYN_207_Y, 2), (DYN_208_B, 1)].all fun (card, amount) =>
  [false, true].all fun amp => [false, true].all fun accept => sap card amount amp accept == some true

end FabTest.DynastyHeroSurgeSimulations
