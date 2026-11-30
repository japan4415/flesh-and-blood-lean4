module

import FabCards.HVY
import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.ClashSimulations

open Fab FabTest.CruSimulationFixtures

private def hero := FabCards.DYN.Meta.DYN_114_meta

private def fight (guardian : Bool) : CardDef :=
  { id := ⟨"clash-test-fighting-card"⟩
    front := {
      name := "Attack fixture", types := [.action], subtypes := [.attack], power := some 6
      supertypes := [.class_ (if guardian then .guardian else .brute)]
      cost := some { actionPoints := 1 } } }

private def top (label : String) (power : Option Int) : CardDef :=
  { id := ⟨"clash-test-reveal-" ++ label⟩
    front := { name := label, types := [.action], power } }

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨hero :: cards⟩, turn := 4, active := some payer
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 2 }

private def declareDefense (s : GameState) (attack defense : CardDef) : Option GameState := do
  let (s, _) ← placeCard s payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  let (s, source) ← placeInHand s payer attack
  let (s, defender) ← placeInHand s opponent defense
  let phase ← runActions s (⟨.player payer, .playCard source⟩ :: (passBoth ++ passBoth))
  runActions phase [⟨.player opponent, .defendCard defender⟩, ⟨.player opponent, .defendDone⟩]

private def resolveClash (s : GameState) : Option (GameState × List Event) := do
  let [trigger] ← some s.pendingTriggers | none
  let stacked ← runActions s [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player opponent, .pickTrigger trigger.id⟩, ⟨.player payer, .pass⟩]
  (step 64 stacked ⟨.player opponent, .pass⟩).toOption

private def tokenClash (defense token : CardDef) (first second : Option (Option Int))
    (expected : Option PlayerId) (guardian : Bool := false) : Option Bool := do
  let attack := fight guardian
  let pCard := top "Attacking hero's card" (first.join)
  let qCard := top "Defending hero's card" (second.join)
  let initial := board [attack, defense, token, pCard, qCard]
  let s ← if first.isSome then (placeCard initial payer .deck pCard).map Prod.fst else some initial
  let s ← if second.isSome then (placeCard s opponent .deck qCard).map Prod.fst else some s
  let waiting ← declareDefense s attack defense
  let (resolved, events) ← resolveClash waiting
  let pDeck := s.zone (.player payer .deck)
  let qDeck := s.zone (.player opponent .deck)
  let reveals := qDeck.map (fun id => Event.revealed opponent id qCard.id) ++
    pDeck.map (fun id => Event.revealed payer id pCard.id)
  return events.take reveals.length == reveals &&
    events.contains (.clashed opponent payer expected) &&
    expected.all (fun winner => events.contains (.tokenCreated winner winner token.id)) &&
    resolved.zone (.player payer .deck) == pDeck && resolved.zone (.player opponent .deck) == qDeck &&
    controlledPermanentCount resolved payer token.id == (if expected == some payer then 1 else 0) &&
    controlledPermanentCount resolved opponent token.id == (if expected == some opponent then 1 else 0)

#guard [FabCards.HVY.HVY_137_R, FabCards.HVY.HVY_138_Y, FabCards.HVY.HVY_139_B, FabCards.HVY.HVY_141_R].all
  fun card => tokenClash card FabCards.TCC.TCC_105 (some (some 2)) (some (some 6)) (some opponent) == some true

#guard [FabCards.HVY.HVY_157_R, FabCards.HVY.HVY_158_Y, FabCards.HVY.HVY_159_B, FabCards.HVY.HVY_162_R].all
  fun card => tokenClash card FabCards.HVY.HVY_240 (some (some 6)) (some (some 2)) (some payer) == some true

#guard [FabCards.HVY.HVY_177_R, FabCards.HVY.HVY_178_Y, FabCards.HVY.HVY_179_B, FabCards.HVY.HVY_182_R].all
  fun card => tokenClash card FabCards.TCC.TCC_107 (some (some 4)) (some (some 4)) none == some true

#guard tokenClash FabCards.HVY.HVY_239_R FabCards.DYN.DYN_243 none (some (some 0)) (some opponent) == some true
#guard tokenClash FabCards.HVY.HVY_239_R FabCards.DYN.DYN_243 (some none) (some (some 0)) (some opponent) == some true

#guard [FabCards.MPG.MPG_061_R, FabCards.MPG.MPG_062_Y, FabCards.MPG.MPG_063_B].all fun card =>
  tokenClash card FabCards.WTR.WTR_075 (some (some 4)) (some (some 2)) (some payer) true == some true

private def noClash : Option Bool := do
  let attack := fight false
  let card := FabCards.MPG.MPG_061_R
  let ready ← declareDefense (board [attack, card]) attack card
  return ready.pendingTriggers.isEmpty

#guard noClash == some true

private def ironGrip : Option Bool := do
  let defense := FabCards.MPG.MPG_025_R
  let attack := fight true
  let winner := top "High power" (some 6)
  let reserve := top "Only card to discard" none
  let (s, _) ← placeInHand (board [defense, attack, winner, reserve]) payer reserve
  let (s, _) ← placeCard s opponent .deck winner
  let waiting ← declareDefense s attack defense
  let (resolved, events) ← resolveClash waiting
  let [discarded] ← some (resolved.zone (.player payer .graveyard)) | none
  return events.contains (.clashed opponent payer (some opponent)) &&
    events.contains (.discarded payer discarded) &&
    (resolved.cardDefOf? discarded).any (·.id == reserve.id)

#guard ironGrip == some true

end FabTest.ClashSimulations
