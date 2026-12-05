module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrDrawReplacementSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVR

private def board (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 40).setLife opponent 40).setPool payer { resources := 5, actionPoints := 4 }

private def attack : CardDef :=
  { id := ⟨"Test attack affected by This Round"⟩
    front := { name := "Test attack affected by This Round", types := [.action], subtypes := [.attack],
               power := some 4, cost := some { actionPoints := 1 }, defense := some 3 } }

private def drawSpell (quantity : Nat) : CardDef :=
  { id := ⟨"Test opposing draw spell"⟩
    front := { name := "Test opposing draw spell", types := [.action], cost := some { actionPoints := 1 },
               playEffect := some { body := .prim (.draw .opposingHero (.const quantity)) } } }

private def talismanCount (s : GameState) : Nat :=
  (s.zone (.player payer .permanent)).countP fun id => (s.cardDefOf? id).any (·.id == EVR_192_B.id)

private def replace (quantity deckCount : Nat) (targetOtherTurn : Bool) : Option Bool := do
  let spell := drawSpell quantity
  let (armed, _) ← placeCard (board [spell, attack, EVR_192_B]) payer .permanent EVR_192_B
  let (armed, _) ← placeCard armed payer .permanent EVR_192_B
  let stocked ← (List.range deckCount).foldlM (fun s _ => (placeCard s opponent .deck attack).map Prod.fst) armed
  let (ready, source) ← placeInHand stocked payer spell
  let queued ← if targetOtherTurn then do
    let work := Frame.run payer source false [] [.prim (.draw .opposingHero (.const quantity))]
    (advance 64 { ready with active := some opponent, pending := work :: ready.pending } []).toOption.map Prod.fst
  else runActions ready (⟨.player payer, .playCard source⟩ :: passBoth)
  let eligible := !targetOtherTurn && quantity > 0 && deckCount > 0
  let finished ← if eligible then runActions queued [⟨.player opponent, .pickMode 1⟩] else some queued
  let used := if eligible then min 2 quantity else 0
  return talismanCount finished == 2 - used &&
    (finished.zone (.player opponent .hand)).length == min deckCount (quantity - used)

#guard [0, 1, 2, 3, 5].all fun quantity => [0, 1, 4].all fun available =>
  [true, false].all fun otherTurn => replace quantity available otherTurn == some true

private def round (withTithes : Bool) : Option Bool := do
  let valda := EVR_019
  let surge := FabCards.WTR.WTR_075
  let (hero, _) ← placeCard (board [valda, surge, EVR_160_B, EVR_192_B, attack]) payer .hero valda
  let ready ← if withTithes then (placeCard hero payer .permanent EVR_192_B).map Prod.fst else some hero
  let (first, _) ← placeCard ready payer .deck attack
  let (second, _) ← placeCard first opponent .deck attack
  let (stocked, card) ← placeInHand second payer EVR_160_B
  let cast ← runActions stocked (⟨.player payer, .playCard card⟩ :: passBoth)
  let drawn ← if withTithes then some cast else resolveSingleTrigger cast
  let nextTurn := { drawn with
    active := some opponent, turn := 4, pending := [.priority opponent 0] }
  let foe := nextTurn.setPool opponent { actionPoints := 2 }
  let (holding, hand) ← placeInHand foe opponent attack
  let play := ⟨.player opponent, .playCard hand⟩ :: (passBoth.reverse ++ passBoth.reverse)
  let weaker ← runActions holding.startTurnEffects play
  let link ← weaker.combat.bind CombatChain.activeLink?
  let expired := ({ holding with active := some payer, turn := 5 }).startTurnEffects
  let strength ← runActions { expired with active := some opponent } play
  let nextLink ← strength.combat.bind CombatChain.activeLink?
  return cast.pendingTriggers.length == (if withTithes then 0 else 1) &&
    (drawn.zone (.player payer .hand)).length == 1 &&
    (drawn.zone (.player opponent .hand)).length == (if withTithes then 0 else 1) &&
    (drawn.poolOf payer).actionPoints == 4 && talismanCount drawn == 0 &&
    linkAttackPower weaker link == 3 && linkAttackPower strength nextLink == 4

#guard [true, false].all fun withTithes => round withTithes == some true

end FabTest.EvrDrawReplacementSimulations
