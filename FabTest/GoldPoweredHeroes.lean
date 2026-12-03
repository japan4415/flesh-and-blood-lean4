module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.GoldPoweredHeroes

open Fab FabCards FabTest.CruSimulationFixtures

private def gold := DYN.DYN_243
private def cog := SEA.SEA_042
private def rum := SEA.SEA_245
private def arrow := SEA.SEA_093
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def deckCard : CardDef :=
  { id := ⟨"Fixture drawn card"⟩, front := { name := "Fixture drawn card", types := [.action] } }

private def drawSpell : CardDef :=
  { id := ⟨"Fixture draw spell"⟩
    front := {
      name := "Fixture draw spell", types := [.instant], cost := some {}
      playEffect := some { body := .prim (.draw .controller (.const 2)) } } }

private def passPriority (s : GameState) : Option GameState := do
  let action ← (legalActions s).find? (·.kind == .pass)
  runActions s [action]

private def board (hero : CardDef) : Option (GameState × ObjId) :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[hero, gold, cog, rum, arrow, deckCard, drawSpell]⟩,
    turn := 8, phase := .actionPhase, active := some payer, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 4 }
  placeCard s payer .hero hero

private def payOneGold (s : GameState) (source : ObjId) : Option GameState := do
  let token ← (transferablePermanents s payer .gold).head?
  runActions s ([act (.activateAbility source 0), act (.pickObjectTarget token)] ++ passBoth)

private def crankOne (s : GameState) (source : ObjId) : Option GameState := do
  let prepared := updateSingleObject s source fun hero => { hero with tapped := false }
  let paid ← payOneGold prepared source
  runActions paid [act (.pickMode 1)]

private def secondCrank (card : CardDef) : Option Bool := do
  let (s, source) ← board card
  let (s, _) ← placeCard s payer .deck deckCard
  let s := createTokens s payer gold.id 3
  let first ← crankOne s source
  let second ← crankOne first source
  let drawn ← resolveSingleTrigger second
  let third ← crankOne drawn source
  return (first.zone (.player payer .hand)).isEmpty && first.pendingTriggers.isEmpty &&
    second.pendingTriggers.length == 1 &&
    (third.zone (.player payer .hand)).length == 1 && third.pendingTriggers.isEmpty &&
    third.crankEventsThisTurn.count payer == 3 && third.controlledGoldCount payer == 0 &&
    controlledPermanentCount third payer cog.id == 3 && (third.obj? source).any (·.tapped)

#guard [SEA.SEA_001, SEA.SEA_002].all fun hero => secondCrank hero == some true

private def harpoon (card : CardDef) : Option Bool := do
  let (s, source) ← board card
  let unfunded := !(legalActions s).contains (act (.activateAbility source 0))
  let paid ← payOneGold (createTokens s payer gold.id 1) source
  let [created] := paid.zone (.player payer .hand) | none
  return unfunded && paid.controlledGoldCount payer == 0 && (paid.obj? source).any (·.tapped) &&
    (paid.cardDefOf? created).any (·.id == arrow.id) && (paid.poolOf payer).actionPoints == 4

#guard [SEA.SEA_082, SEA.SEA_083].all fun hero => harpoon hero == some true

private def load (ownTurn : Bool) : Option Bool := do
  let (s, _) ← board SEA.SEA_083
  let (s, _) ← placeCard s payer .deck deckCard
  let (s, _) ← placeCard s payer .deck arrow
  let (s, spell) ← placeInHand s payer drawSpell
  let ready := { s with active := some (if ownTurn then payer else opponent) }
  let cast ← runActions ready [act (.playCard spell)]
  let drawn ← passPriority cast >>= passPriority
  if !ownTurn then return drawn.pendingTriggers.isEmpty
  let [first, second] := drawn.pendingTriggers | none
  let entered ← runActions drawn [act (.pickTriggerStart payer), act (.pickTrigger first.id), act (.pickTrigger second.id)]
  let offered ← runActions entered passBoth
  let .chooseShuffleCards player 1 [choice] _ _ _ :: _ := offered.pending | none
  let loaded ← runActions offered [act (.pickShuffleCard (some choice)), act (.pickShuffleCard none)]
  let [installed] := loaded.zone (.player payer .arsenal) | none
  let finished ← runActions loaded passBoth
  return player == payer && (finished.obj? installed).any (!·.faceDown) &&
    (finished.cardDefOf? installed).any (·.id == arrow.id) && (finished.zone (.player payer .hand)).length == 1

#guard [true, false].all fun ownTurn => load ownTurn == some true

private def scurv : Option Bool := do
  let (s, source) ← board SEA.SEA_123
  let withRum ← payOneGold (createTokens s payer gold.id 1) source
  let [drink] := withRum.zone (.player payer .permanent) | none
  let ready := updateSingleObject withRum source fun hero => { hero with tapped := false }
  let activated ← runActions ready [act (.activateAbility drink 0)]
  let rewarded ← resolveSingleTrigger activated
  let done ← runActions rewarded passBoth
  return (withRum.poolOf payer).resources == 4 && (done.poolOf payer).resources == 5 &&
    done.locate drink == none && (done.obj? source).any (·.tapped)

#guard scurv == some true

end FabTest.GoldPoweredHeroes
