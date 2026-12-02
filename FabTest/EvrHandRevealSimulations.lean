module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrHandRevealSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVR

private def board (cards : List CardDef) (turnPlayer : PlayerId := payer) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some turnPlayer, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { resources := 5, actionPoints := 3 }

private def filler (index : Nat) (kind : CardType := .action) (attack : Bool := false) : CardDef :=
  let name := "Test reveal card " ++ toString index
  { id := ⟨name⟩, front := { name, types := [kind], subtypes := if attack then [.attack] else [] } }

private def revealedIds (events : List Event) : List ObjId :=
  events.filterMap fun
    | .revealed player id _ => if player == opponent then some id else none
    | _ => none

private def select (player : PlayerId) (id : Option ObjId) : Action := ⟨.player player, .pickShuffleCard id⟩

private def pry (card : CardDef) (quantity handSize : Nat) (offTurn bottom : Bool) : Option Bool := do
  let card := if offTurn then { card with front := { card.front with instantTiming := some .offTurn } } else card
  let hands := (List.range handSize).map (filler ·)
  let top := filler 10
  let initial := board (card :: top :: hands) (if offTurn then opponent else payer)
  let (stocked, _) ← placeCard initial opponent .deck top
  let holding ← hands.foldlM (fun s face => (placeInHand s opponent face).map Prod.fst) stocked
  let (ready, source) ← placeInHand holding payer card
  let declared ← runActions ready [⟨.player payer, .playCard source offTurn⟩,
    ⟨.player payer, .pickHeroTarget opponent⟩]
  let (passing, events) ← (step 64 declared ⟨.player payer, .pass⟩).toOption
  let (resolved, moreEvents) ← (step 64 passing ⟨.player opponent, .pass⟩).toOption
  let hand := ready.zone (.player opponent .hand)
  let count := if offTurn then handSize else min handSize quantity
  let chosen := hand.reverse.take count
  let selecting := count > 0 && count < handSize
  let (offered, more) ← if selecting then do
      let marked ← runActions resolved (chosen.map (fun id => select opponent (some id)))
      (step 64 marked (select opponent none)).toOption
    else some (resolved, [])
  let final ← if count == 0 then some offered else if bottom then do
      let id ← chosen.head?
      runActions offered [select payer (some id), select payer none]
    else runActions offered [select payer none]
  let shown := revealedIds (events ++ moreEvents ++ more)
  let outside := hand.filter (!chosen.contains ·)
  let topReachedHand := (final.zone (.player opponent .hand)).any fun id => (final.cardDefOf? id).any (·.id == top.id)
  return shown.length == count && (if selecting then shown == chosen else shown == hand) &&
    (!selecting || !(legalActions resolved).contains (select opponent none)) &&
    outside.all (fun id => !(legalActions offered).contains (select payer (some id))) &&
    (final.zone (.player opponent .hand)).length == handSize &&
    topReachedHand == (bottom && count > 0)

#guard [(EVR_128_R, 3), (EVR_129_Y, 2), (EVR_130_B, 1)].all fun (card, count) =>
  [0, 1, 4].all fun handSize => [true, false].all fun offTurn => [true, false].all fun bottom =>
    pry card count handSize offTurn bottom == some true

private def bingo (kind : CardType) (attack hasHand : Bool) : Option Bool := do
  let face := filler 1 kind attack
  let spare := filler 2 .instant
  let draw := filler 3 .instant
  let (deck, _) ← placeCard (board [EVR_156_R, face, spare, draw]) payer .deck draw
  let withSpare ← if hasHand then (placeInHand deck opponent spare).map Prod.fst else some deck
  let (held, reply) ← if hasHand then placeInHand withSpare opponent face else some (withSpare, ⟨0⟩)
  let (ready, name) ← placeInHand held payer EVR_156_R
  let defending ← runActions ready (⟨.player payer, .playCard name⟩ :: (passBoth ++ passBoth))
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let revealed ← resolveSingleTrigger hit
  let outcome ← if hasHand then runActions revealed [select opponent (some reply), select opponent none]
    else some revealed
  let link ← outcome.combat.bind CombatChain.activeLink?
  return (outcome.zone (.player payer .hand)).length == (if hasHand && kind == .action && !attack then 1 else 0) &&
    linkHasKeyword outcome link .goAgain == (hasHand && kind == .action && attack) &&
    outcome.lifeOf opponent == 35

#guard [(CardType.action, true), (.action, false), (.instant, false)].all fun (kind, attack) =>
  [true, false].all fun hasHand => bingo kind attack hasHand == some true

end FabTest.EvrHandRevealSimulations
