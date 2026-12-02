module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.UprFusionTriggerSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.UPR

private def actionData (name : String) (talent : Talent) : CardDef :=
  { id := ⟨name⟩
    front :=
      { name, types := [.action], supertypes := [.talent talent]
        cost := some { actionPoints := 1 }, pitch := some 1 } }

private def ice := actionData "Ice Fusion witness" .ice
private def earth := actionData "Earth Fusion witness" .earth

private def iceSpell : CardDef :=
  FabCards.ELE.singleTalentFusion (actionData "Ice Fusion test spell" .elemental) .ice []

private def earthSpell : CardDef :=
  FabCards.ELE.singleTalentFusion (actionData "Earth Fusion test spell" .elemental) .earth []

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards ++ [ice, earth, iceSpell, earthSpell, FabCards.ELE.ELE_111]⟩
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase,
      pending := [.priority payer 0] }
  let s := (s.setLife payer 30).setLife opponent 30
  let s := s.setPool payer { actionPoints := 6, resources := 10 }
  s.setPool opponent { actionPoints := 1, resources := 8 }

private def play (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (⟨.player payer, .playCard id⟩ :: passBoth)

private def fuse (s : GameState) (talent : Talent) (reveal : Bool) : Option GameState := do
  let (spell, witness) := if talent == .ice then (iceSpell, ice) else (earthSpell, earth)
  let (s, id) ← placeInHand s payer spell
  let (s, material) ← placeInHand s payer witness
  let cost ← runActions s [⟨.player payer, .playCard id⟩, ⟨.player payer, .pickMay reveal⟩]
  if reveal then runActions cost [⟨.player payer, .pickHandCostCard material⟩] else some cost

private def resolveForHero (s : GameState) (target : PlayerId) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id (some target)⟩] ++ passBoth)

private def weather (card : CardDef) (count : Nat) (take : PlayerId) : Option Bool := do
  let initial ← play (board [card]) card
  let declined ← fuse initial .ice false
  let afterDeclined ← runActions declined passBoth
  let otherTalent ← fuse afterDeclined .earth true
  let afterOther ← runActions otherTalent passBoth
  let paid ← fuse afterOther .ice true
  let resolved ← resolveForHero paid take
  let body ← runActions resolved passBoth
  let second ← fuse body .ice true
  let originalSource := initial.delayedTriggers.head?.map (·.source)
  let tokenCount := fun hero => controlledPermanentCount resolved hero FabCards.ELE.ELE_111.id
  return initial.delayedTriggers.length == 1 && declined.pendingTriggers.isEmpty &&
    otherTalent.pendingTriggers.isEmpty && afterOther.delayedTriggers.length == 1 &&
    paid.delayedTriggers.isEmpty && tokenCount take == count &&
    tokenCount (if take == payer then opponent else payer) == 0 &&
    (resolved.zone .stack).length == 1 && second.pendingTriggers.all (fun trigger =>
      some trigger.source != originalSource)

#guard [(UPR_141_R, 4), (UPR_142_Y, 3), (UPR_143_B, 2)].all fun (card, count) =>
  [payer, opponent].all fun target => weather card count target == some true

private def expireWeather : Option Bool := do
  let armed ← play (board [UPR_143_B]) UPR_143_B
  let (finished, _) ← microStep { armed with pending := [.endTurnCleanup payer] }
  return armed.delayedTriggers.length == 1 && finished.delayedTriggers.isEmpty

#guard expireWeather == some true

private def chill : Option Bool := do
  let live ← play (board [UPR_140_B]) UPR_140_B
  let aura ← (live.zone (.player payer .permanent)).head?
  let spent ← (List.range 3).foldlM (fun (state : GameState) _ => do
    let paid ← fuse state .ice true
    let payment ← resolveForHero paid opponent
    let response ← runActions payment [⟨.player opponent, .pickMay true⟩]
    if (response.obj? aura).any (fun source => source.counterCount (.named "frost") == 0) then
      let destroyed ← resolveSingleTrigger response
      runActions destroyed passBoth
    else runActions response passBoth) live
  let later ← fuse spent .ice true
  return (live.obj? aura).any (fun source => source.counterCount (.named "frost") == 3) &&
    (spent.locate aura).isNone && (spent.zone (.player payer .graveyard)).length == 4 &&
    (spent.poolOf opponent).resources == 2 && later.pendingTriggers.isEmpty

#guard chill == some true

private def destroyBeforeTrigger : Option Bool := do
  let live ← play (board [UPR_140_B]) UPR_140_B
  let aura ← (live.zone (.player payer .permanent)).head?
  let paid ← fuse live .ice true
  let removed := (destroyObject paid aura).1
  let resolved ← resolveForHero removed opponent
  return resolved.pendingTriggers.isEmpty && (resolved.poolOf opponent).resources == 8 &&
    !(legalActions resolved).contains ⟨.player opponent, .pickMay true⟩

#guard destroyBeforeTrigger == some true

end FabTest.UprFusionTriggerSimulations
