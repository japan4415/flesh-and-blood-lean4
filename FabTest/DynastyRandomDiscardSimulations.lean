module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.DynastyRandomDiscardSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.DYN

private def low : CardDef :=
  { id := ⟨"Test low attack for random discard"⟩
    front := { name := "Low attack", types := [.action], subtypes := [.attack], power := some 4 } }

private def high : CardDef :=
  { id := ⟨"Test high attack for random discard"⟩
    front := { name := "High attack", types := [.action], subtypes := [.attack], power := some 6 } }

private def randomCost : CardDef :=
  { id := ⟨"Test payment with random discard"⟩
    front :=
      { name := "Random discard payment", types := [.action],
        cost := some { actionPoints := 1, resources := 1 },
        playEffect := some { extraCosts := [{ cost := .discardRandom 1 }] } } }

private def board (cards : List CardDef) (tp : PlayerId := payer) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨low :: high :: cards⟩, active := some tp, turn := 4,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority tp 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 2 }

private def resolveOrdered (s : GameState) (triggers : List PendingTrigger) :
    Option (GameState × List Event) := do
  let tp ← s.active
  let begin ← runActions s (⟨.player tp, .pickTriggerStart payer⟩ ::
    triggers.map fun trigger => ⟨.player payer, .pickTrigger trigger.id⟩)
  let passes := if tp == payer then passBoth else passBoth.reverse
  ((List.replicate triggers.length passes).flatten).foldlM (fun (state, events) action => do
    let (next, emitted) ← (step 64 state action).toOption
    return (next, events ++ emitted)) (begin, [])

private def withEffect (s : GameState) (effect : Prim) : GameState :=
  { s with pending := [.run payer ⟨0⟩ false [] [.prim effect], .flushTriggers] ++ s.pending }

private def skull (random : Bool) : Option Bool := do
  let (s, id) ← placeInHand (board [DYN_008_R]) payer DYN_008_R
  let eff := if random then Prim.discardRandom .controller (.const 1)
    else .discardChoice .controller .any (.const 1)
  let (choice, _) ← (advance 64 (withEffect s eff) []).toOption
  let resolved ← if random then some choice else
    if choice.pendingTriggers.isEmpty && (choice.zone (.player payer .hand)).contains id then
      runActions choice [⟨.player payer, .pickDiscardCard id⟩]
    else some choice
  let done ← if random then (resolveOrdered resolved resolved.pendingTriggers).map Prod.fst else some resolved
  return resolved.pendingTriggers.length == (if random then 1 else 0) &&
    (resolved.poolOf payer).resources == 2 &&
    (done.poolOf payer).resources == (if random then 3 else 2) &&
    (done.zone (.player payer .graveyard)).length == 1

#guard skull true == some true
#guard skull false == some true

private def paidDiscard : Option Bool := do
  let (s, cast) ← placeInHand (board [randomCost, DYN_008_R]) payer randomCost
  let (s, other) ← placeInHand s payer low
  let (s, skullId) ← placeInHand s payer DYN_008_R
  let choosing ← runActions s [⟨.player payer, .playCard cast⟩]
  let (paid, events) ← (step 64 choosing ⟨.chance, .shuffleOrder [skullId, other]⟩).toOption
  let [trigger] := paid.pendingTriggers | none
  let (resolved, _) ← resolveOrdered paid [trigger]
  return events.contains (.discardedAtRandom payer trigger.source) &&
    (paid.poolOf payer).resources == 1 && (paid.poolOf payer).actionPoints == 0 &&
    (resolved.poolOf payer).resources == 2 &&
    (paid.zone .stack).length == 1 && (resolved.zone .stack).length == 1

#guard paidDiscard == some true

private def beaten (activePlayer : PlayerId) (accept : Bool) : Option Bool := do
  let (s, tracks) ← placeCard (board [DYN_006] activePlayer) payer .legs DYN_006
  let (s, _) ← placeInHand s payer high
  let (queued, _) ← (advance 64 (withEffect s (.discardRandom .controller (.const 1))) []).toOption
  let (optional, _) ← resolveOrdered queued queued.pendingTriggers
  let done ← runActions optional [⟨.player payer, .pickMay accept⟩]
  return queued.pendingTriggers.length == 1 &&
    (done.locate tracks).isNone == accept &&
    (done.poolOf payer).actionPoints == (if accept && activePlayer == payer then 2 else 1)

#guard [payer, opponent].all fun player => [false, true].all fun accept => beaten player accept == some true

private def berserk (returnCard : CardDef) (firstBanish topLarge : Bool) (copies : Nat) : Option Bool := do
  let top := if topLarge then high else low
  let initial := (board [DYN_009_Y, returnCard]).setPool payer { actionPoints := 1, resources := copies }
  let ready ← (List.range copies).foldlM (fun s _ => do
    let (s, card) ← placeInHand s payer DYN_009_Y
    runActions s (⟨.player payer, .playCard card⟩ :: passBoth)) initial
  let (s, topId) ← placeCard ready payer .deck top
  let (s, _) ← placeInHand s payer returnCard
  let (queued, _) ← (advance 64 (withEffect s (.discardRandom .controller (.const 1))) []).toOption
  let isReturn (trigger : PendingTrigger) := trigger.sourceLki.cardId == some returnCard.id
  let returns := queued.pendingTriggers.filter isReturn
  let watchers := queued.pendingTriggers.filter (!isReturn ·)
  let order := if firstBanish then returns ++ watchers else watchers ++ returns
  let (done, events) ← resolveOrdered queued order
  let qualifies := returnCard.front.power.any (fun power => decide (6 ≤ power))
  let shouldBanish := copies > 0 && qualifies && firstBanish
  let shouldDraw := shouldBanish && topLarge
  let names (zone : ZoneKind) := (done.zone (.player payer zone)).filterMap fun id =>
    (done.cardDefOf? id).map (·.id)
  return returns.length == 1 && watchers.length == (if qualifies then copies else 0) &&
    events.count (.revealed payer topId top.id) == (if shouldBanish then 1 else 0) &&
    names .banished == (if shouldBanish then [returnCard.id] else []) &&
    names .hand == (if shouldDraw then [top.id] else []) &&
    names .deck == ((if shouldDraw then [] else [top.id]) ++ if shouldBanish then [] else [returnCard.id])

#guard [DYN_010_R, DYN_011_Y, DYN_012_B].all fun card =>
  [false, true].all fun banishFirst => [false, true].all fun large =>
    [0, 1, 2].all fun copies => berserk card banishFirst large copies == some true

end FabTest.DynastyRandomDiscardSimulations
