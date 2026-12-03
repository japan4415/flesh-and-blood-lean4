module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.MixedArcaneBatch

open Fab FabCards FabTest.CruSimulationFixtures

private def ally : CardDef :=
  { id := ⟨"singe-fixture-ally"⟩
    front := { name := "Fixture ally", subtypes := [.ally], power := some 1, life := some 5 } }

private def board (spell : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[spell, ally]⟩, active := some payer, turn := 2,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 2, resources := 2 }

private def act (action : ActionKind) : Action := ⟨.player payer, action⟩

private def singe (spell : CardDef) (count : Nat) (amp : Option Nat) (departed : Bool) :
    Option Bool := do
  let (s, own) ← placeCard (board spell) payer .permanent ally
  let (s, one) ← placeCard s opponent .permanent ally
  let (s, two) ← placeCard s opponent .permanent ally
  let (s, three) ← placeCard s opponent .permanent ally
  let (s, four) ← placeCard s opponent .permanent ally
  let (s, faceDown) ← placeCard s opponent .permanent ally
  let concealed := updateSingleObject s faceDown (fun obj => { obj with faceDown := true })
  let (s, spellId) ← placeInHand concealed payer spell
  let initial := if amp.isSome then (execPrim s payer spellId [] (.amp .controller 2)).1 else s
  let declaring ← runActions initial [act (.playCard spellId), act (.pickHeroTarget opponent)]
  let targets := [one, two, three].take count
  let selected ← runActions declaring ((targets.map (act ∘ .pickShuffleCard ∘ some)) ++ [act (.pickShuffleCard none)])
  let prepared ← if departed then do
      let (moved, _) ← moveObj selected one (.player opponent .graveyard)
      pure moved
    else some selected
  let selectingOrder ← runActions prepared passBoth
  let resolved ← match amp with
    | some index => runActions selectingOrder [act (.pickMode index)]
    | none => some selectingOrder
  let expected (id : ObjId) := if targets.contains id then 4 - (if amp == some 1 && id == one then 2 else 0) else 5
  let lives := [one, two, three, four].filter (fun id => !departed || id != one)
  let offered := legalActions declaring
  let recorded := resolved.arcaneDamageThisTurn
  return spell.wfBool && (declaring.poolOf payer).resources == 2 && (selected.poolOf payer).resources == 1 &&
    !offered.contains (act (.pickShuffleCard (some own))) &&
    !offered.contains (act (.pickShuffleCard (some faceDown))) &&
    lives.all (fun id => ((livingPermanent? resolved id).map Prod.snd) == some (expected id)) &&
    (livingPermanent? resolved own).any (·.2 == 5) &&
    resolved.lifeOf opponent == (if amp == some 0 then 17 else 19) &&
    recorded.countP (fun damage => damage.permanentTarget.isSome) == count - (if departed then 1 else 0) &&
    recorded.countP (fun damage => damage.permanentTarget.isNone) == 1

#guard [(UPR.UPR_179_R, 3), (UPR.UPR_180_Y, 2), (UPR.UPR_181_B, 1)].all fun (spell, count) =>
  singe spell count none false == some true && singe spell 0 none false == some true &&
  singe spell count (some 0) false == some true && singe spell count (some 1) false == some true &&
  singe spell count none true == some true

end FabTest.MixedArcaneBatch
