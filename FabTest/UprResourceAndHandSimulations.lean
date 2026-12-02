module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.UprResourceAndHandSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.UPR

private def board (cards : List CardDef) (active : PlayerId := payer) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, active := some active, turn := 5,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 2, resources := 3 }

private def instant (name : String) (color : ColorStrip) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.instant], color := some color } }

private def equipment (red opposing : Bool) : Option Bool := do
  let spell := instant "Test prior play for equipment" (if red then .red else .blue)
  let gear := if opposing then UPR_167 else UPR_085
  let (s, item) ← placeCard (board [gear, spell]) payer .chest gear
  let (s, card) ← placeInHand s payer spell
  let activate : Action := ⟨.player payer, .activateAbility item 0⟩
  let prior ← runActions s [⟨.player payer, .playCard card⟩]
  let window := if opposing then { prior with active := some opponent } else prior
  let canUse := (legalActions window).contains activate
  let outcome ← if canUse then runActions window (activate :: passBoth) else some window
  return !(legalActions s).contains activate && canUse == (red || opposing) &&
    (outcome.zone (.player payer .graveyard)).any (fun id => (outcome.cardDefOf? id).any (·.id == gear.id)) == canUse &&
    (outcome.poolOf payer).resources == (if canUse then 4 else 3)

#guard [false, true].all fun red => [false, true].all fun opposing =>
  equipment red opposing == some true

private def reflex (card : CardDef) (cost : Nat) (bonus : Nat) : Option Bool := do
  let attack : CardDef :=
    { id := ⟨"Test attack for Rapid Reflex"⟩
      front :=
        { name := "Test attack for Rapid Reflex", types := [.action], subtypes := [.attack]
          power := some 3, defense := some 3, cost := some { actionPoints := 1, resources := cost } } }
  let (s, attackId) ← placeInHand (board [card, attack]) payer attack
  let (s, reaction) ← placeInHand s payer card
  let played ← runActions s (⟨.player payer, .playCard attackId⟩ :: (passBoth ++ passBoth))
  let window ← runActions played (⟨.player opponent, .defendDone⟩ :: passBoth)
  let use : Action := ⟨.player payer, .playCard reaction⟩
  let canUse := (legalActions window).contains use
  let finished ← if canUse then runActions window (use :: passBoth) else some window
  let link ← finished.combat.bind CombatChain.activeLink?
  return canUse == (cost == 0) && linkAttackPower finished link == 3 + (if canUse then bonus else 0)

#guard [(UPR_162_R, 3), (UPR_163_Y, 2), (UPR_164_B, 1)].all fun (card, bonus) =>
  [0, 1].all fun cost => reflex card cost bonus == some true

private def handCycle (card : CardDef) (maximum amount : Nat) : Option Bool := do
  let hand := (List.range 5).map fun idx => instant s!"Test hand card {idx}" .yellow
  let deck := (List.range 5).map fun idx => instant s!"Test deck card {idx}" .blue
  let (s, cast) ← placeInHand (board (card :: hand ++ deck)) payer card
  let (s, picks) ← hand.foldlM (fun (s, ids) c => do
    let (held, id) ← placeInHand s payer c
    return (held, ids ++ [id])) (s, [])
  let stocked ← deck.reverse.foldlM (fun s c => (placeCard s payer .deck c).map Prod.fst) s
  let waiting ← runActions stocked (⟨.player payer, .playCard cast⟩ :: passBoth)
  let .chooseShuffleCards player remaining _ _ _ _ :: _ := waiting.pending | none
  let choices := (picks.take amount).map fun id => (⟨.player payer, .pickShuffleCard (some id)⟩ : Action)
  let (finished, events) ← (step 64 (← runActions waiting choices) ⟨.player payer, .pickShuffleCard none⟩).toOption
  let newDeck := (finished.zone (.player payer .deck)).filterMap (fun id => (finished.cardDefOf? id).map (·.id))
  let newHand := (finished.zone (.player payer .hand)).filterMap (fun id => (finished.cardDefOf? id).map (·.id))
  return player == payer && remaining == maximum &&
    newDeck == ((deck.drop amount ++ hand.take amount).map (·.id)) &&
    newHand.length == 5 && (deck.take amount).all (fun c => newHand.contains c.id) &&
    !(events.any fun event => match event with | .revealed .. => true | _ => false) &&
    (finished.poolOf payer).actionPoints == 2

#guard [(UPR_197_R, 4), (UPR_198_Y, 3), (UPR_199_B, 2)].all fun (card, maximum) =>
  [0, 1, maximum].all fun amount => handCycle card maximum amount == some true

end FabTest.UprResourceAndHandSimulations
